module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_02933.Defs

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Nonautonomous Invariant Graphs, Fiberwise Intensity, and Uniform Sampling

Extension of attractor intensity and the continuous-to-discrete sampling theorem to nonautonomous
cocycles and uniformly attracting invariant graphs (`arXiv:2608.02933`, Sections 4.1–4.2):
skew-product semiflows, invariant and uniformly attracting graphs, fiber basins, uniform fiberwise
intensity, uniform fiber margins, autonomous reduction, sampled nonautonomous intensity, time
alignment over invertible base flows, mutual reachability inclusions, explicit sampling bounds, and
$O(h)$ convergence rate under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.02933».skewProductSemiflow`,
  `Papers.«arxiv-2608.02933».continuous_skewProductSemiflow_apply`
* `Papers.«arxiv-2608.02933».invariantGraphSet`, `Papers.«arxiv-2608.02933».IsInvariantGraph`,
  `Papers.«arxiv-2608.02933».IsUniformlyAttractingGraph`, `Papers.«arxiv-2608.02933».fiberBasin`,
  `Papers.«arxiv-2608.02933».fiberBasinAt`,
  `Papers.«arxiv-2608.02933».IsUniformlyAttractingGraph.isOpen_fiberBasin`
* `Papers.«arxiv-2608.02933».naExactReachableSet`, `Papers.«arxiv-2608.02933».naReachableSet`,
  `Papers.«arxiv-2608.02933».naIntensityENNReal`, `Papers.«arxiv-2608.02933».naIntensity`,
  `Papers.«arxiv-2608.02933».exists_pos_fiber_margin_of_compactlyContained`,
  `Papers.«arxiv-2608.02933».naIntensityENNReal_const_eq`,
  `Papers.«arxiv-2608.02933».naIntensity_const_eq`
* `Papers.«arxiv-2608.02933».naDiscreteExactReachable`,
  `Papers.«arxiv-2608.02933».naDiscreteReachableSet`,
  `Papers.«arxiv-2608.02933».naSampledIntensityENNReal`,
  `Papers.«arxiv-2608.02933».naSampledIntensity`,
  `Papers.«arxiv-2608.02933».naDiscreteReachableSet_subset_naReachableSet`,
  `Papers.«arxiv-2608.02933».norm_naControlledTrajectory_sub_naFlow_lt`,
  `Papers.«arxiv-2608.02933».exists_aligned_naControlledTrajectory`,
  `Papers.«arxiv-2608.02933».naReachableSet_subset_naDiscreteReachableSet`,
  `Papers.«arxiv-2608.02933».naSampledIntensity_bounds`,
  `Papers.«arxiv-2608.02933».div_naSampledIntensity_bounds_of_pos`,
  `Papers.«arxiv-2608.02933».tendsto_naSampledIntensity_div`,
  `Papers.«arxiv-2608.02933».isBigO_naSampledIntensity_div_sub`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933`): `\label{sec:nonautonomous}`,
  `\label{subsec:skew-product-framework}`, `\label{def:attracting-invariant-graph}`,
  `\label{def:nonautonomous-intensity}`, `\label{rem:uniform-over-base}`,
  `\label{subsec:nonautonomous-sampling}`, `\label{def:sampled-na-intensity}`,
  `\label{eq:na-discrete-continuous-inclusion}`, `\label{eq:na-gronwall-one-step}`,
  `\label{lem:nonautonomous-time-alignment}`, `\label{eq:na-continuous-discrete-inclusion}`,
  `\label{thm:nonautonomous-sampling}`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Skew-Product Semiflow, Invariant Graphs, and Fiber Basins -/

section GraphSet
variable {Ω E : Type*}

/-- The **graph** $\mathcal{A} = \{(\omega, a(\omega)) : \omega \in \Omega\}$ of `a : Ω → E`. -/
def invariantGraphSet (a : Ω → E) : Set (Ω × E) := { p | p.2 = a p.1 }
theorem invariantGraphSet_def (a : Ω → E) : invariantGraphSet a = { p | p.2 = a p.1 } := rfl
@[simp, grind =] theorem mem_invariantGraphSet_iff {a : Ω → E} {p : Ω × E} :
    p ∈ invariantGraphSet a ↔ p.2 = a p.1 := Iff.rfl
theorem invariantGraphSet_eq_range (a : Ω → E) :
    invariantGraphSet a = range (fun ω ↦ (ω, a ω)) := by ext ⟨ω, x⟩; simp [eq_comm]
theorem invariantGraphSet_nonempty [Nonempty Ω] (a : Ω → E) : (invariantGraphSet a).Nonempty :=
  let ⟨ω⟩ := ‹Nonempty Ω›; ⟨(ω, a ω), rfl⟩

/-- Over a compact base `Ω`, the graph of any continuous map `a : Ω → E` is compact in `Ω × E`. -/
theorem isCompact_invariantGraphSet [TopologicalSpace Ω] [TopologicalSpace E] [CompactSpace Ω]
    {a : Ω → E} (ha : Continuous a) : IsCompact (invariantGraphSet a) := by
  rw [invariantGraphSet_eq_range]; exact isCompact_range (continuous_id.prodMk ha)
end GraphSet

section SkewProductAndBasin
variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (θ : Flow ℝ Ω) (f : Ω → E → E) (hcont : Continuous (Function.uncurry f))
  {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))

/-- The **skew-product semiflow** $\Pi_t(\omega, x) = (\theta_t \omega, \varphi(t, \omega, x))$. -/
def skewProductSemiflow (t : ℝ) (p : Ω × E) : Ω × E := (θ t p.1, naFlow θ f hcont hL t p.1 p.2)
theorem skewProductSemiflow_def (t : ℝ) (p : Ω × E) :
    skewProductSemiflow θ f hcont hL t p = (θ t p.1, naFlow θ f hcont hL t p.1 p.2) := rfl
@[simp, grind =] theorem skewProductSemiflow_fst (t : ℝ) (p : Ω × E) :
    (skewProductSemiflow θ f hcont hL t p).1 = θ t p.1 := rfl
@[simp, grind =] theorem skewProductSemiflow_snd (t : ℝ) (p : Ω × E) :
    (skewProductSemiflow θ f hcont hL t p).2 = naFlow θ f hcont hL t p.1 p.2 := rfl
@[simp, grind =] theorem skewProductSemiflow_zero (p : Ω × E) :
    skewProductSemiflow θ f hcont hL 0 p = p :=
  Prod.ext (θ.map_zero_apply p.1) (naFlow_zero θ f hcont hL p.1 p.2)

/-- Semiflow property $\Pi_{t + s} = \Pi_t \circ \Pi_s$ for $t, s \ge 0$. -/
theorem skewProductSemiflow_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (p : Ω × E) :
    skewProductSemiflow θ f hcont hL (t + s) p =
      skewProductSemiflow θ f hcont hL t (skewProductSemiflow θ f hcont hL s p) :=
  Prod.ext (θ.map_add t s p.1) (naFlow_add θ f hcont hL ht hs p.1 p.2)

/-- Joint continuity of `(ω, x) ↦ skewProductSemiflow θ f hcont hL t (ω, x)` for `t ≥ 0`. -/
theorem continuous_skewProductSemiflow_apply {t : ℝ} (ht : 0 ≤ t) :
    Continuous (skewProductSemiflow θ f hcont hL t) :=
  ((θ.continuous_toFun t).comp continuous_fst).prodMk (continuous_naFlow_apply θ f hcont hL ht)

/-- A continuous map `a : Ω → E` is an **invariant graph** if $a(\theta_t \omega) =
\varphi(t, \omega, a(\omega))$ for all $t \ge 0$ and $\omega \in \Omega$. -/
def IsInvariantGraph (a : Ω → E) : Prop :=
  Continuous a ∧ ∀ t ≥ 0, ∀ ω : Ω, a (θ t ω) = naFlow θ f hcont hL t ω (a ω)
theorem isInvariantGraph_def (a : Ω → E) : IsInvariantGraph θ f hcont hL a =
    (Continuous a ∧ ∀ t ≥ 0, ∀ ω : Ω, a (θ t ω) = naFlow θ f hcont hL t ω (a ω)) := rfl
@[grind =] theorem isInvariantGraph_iff {a : Ω → E} : IsInvariantGraph θ f hcont hL a ↔
    Continuous a ∧ ∀ t ≥ 0, ∀ ω : Ω, a (θ t ω) = naFlow θ f hcont hL t ω (a ω) := Iff.rfl

/-- An invariant graph `a : Ω → E` is **uniformly attracting** if an open neighborhood `U` of
`invariantGraphSet a` satisfies $\sup_{(\omega, x) \in U} \|\varphi(t, \omega, x) -
a(\theta_t \omega)\| \to 0$ as $t \to \infty$. -/
def IsUniformlyAttractingGraph (a : Ω → E) : Prop :=
  IsInvariantGraph θ f hcont hL a ∧ ∃ U : Set (Ω × E), IsOpen U ∧ invariantGraphSet a ⊆ U ∧
    ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ p ∈ U, ‖naFlow θ f hcont hL t p.1 p.2 - a (θ t p.1)‖ < ε
theorem isUniformlyAttractingGraph_def (a : Ω → E) : IsUniformlyAttractingGraph θ f hcont hL a =
    (IsInvariantGraph θ f hcont hL a ∧ ∃ U : Set (Ω × E), IsOpen U ∧ invariantGraphSet a ⊆ U ∧
      ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ p ∈ U, ‖naFlow θ f hcont hL t p.1 p.2 - a (θ t p.1)‖ < ε) := rfl
@[grind =] theorem isUniformlyAttractingGraph_iff {a : Ω → E} :
    IsUniformlyAttractingGraph θ f hcont hL a ↔
      IsInvariantGraph θ f hcont hL a ∧ ∃ U : Set (Ω × E), IsOpen U ∧ invariantGraphSet a ⊆ U ∧
        ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ p ∈ U,
          ‖naFlow θ f hcont hL t p.1 p.2 - a (θ t p.1)‖ < ε := Iff.rfl

/-- The **fiber basin** $\mathcal{B}(\mathcal{A}) = \{(\omega, x) : \|\varphi(t, \omega, x) -
a(\theta_t \omega)\| \to 0\}$. -/
def fiberBasin (a : Ω → E) : Set (Ω × E) :=
  { p | Tendsto (fun t ↦ ‖naFlow θ f hcont hL t p.1 p.2 - a (θ t p.1)‖) atTop (𝓝 0) }
theorem fiberBasin_def (a : Ω → E) : fiberBasin θ f hcont hL a =
    { p | Tendsto (fun t ↦ ‖naFlow θ f hcont hL t p.1 p.2 - a (θ t p.1)‖) atTop (𝓝 0) } := rfl
@[simp, grind =] theorem mem_fiberBasin_iff {a : Ω → E} {p : Ω × E} :
    p ∈ fiberBasin θ f hcont hL a ↔
      Tendsto (fun t ↦ ‖naFlow θ f hcont hL t p.1 p.2 - a (θ t p.1)‖) atTop (𝓝 0) := Iff.rfl

/-- The **fiber basin section** $\mathcal{B}_\omega(\mathcal{A})$ above `ω : Ω`. -/
def fiberBasinAt (a : Ω → E) (ω : Ω) : Set E := { x | (ω, x) ∈ fiberBasin θ f hcont hL a }
theorem fiberBasinAt_def (a : Ω → E) (ω : Ω) :
    fiberBasinAt θ f hcont hL a ω = { x | (ω, x) ∈ fiberBasin θ f hcont hL a } := rfl
@[simp, grind =] theorem mem_fiberBasinAt_iff {a : Ω → E} {ω : Ω} {x : E} :
    x ∈ fiberBasinAt θ f hcont hL a ω ↔ (ω, x) ∈ fiberBasin θ f hcont hL a := Iff.rfl

/-- Two-way invariance of `fiberBasin` along `skewProductSemiflow` for `t ≥ 0`. -/
theorem skewProductSemiflow_mem_fiberBasin_iff (a : Ω → E) {t : ℝ} (ht : 0 ≤ t) (p : Ω × E) :
    skewProductSemiflow θ f hcont hL t p ∈ fiberBasin θ f hcont hL a ↔
      p ∈ fiberBasin θ f hcont hL a := by
  simp only [mem_fiberBasin_iff, skewProductSemiflow_fst, skewProductSemiflow_snd]
  refine ⟨fun h ↦ (h.comp (tendsto_atTop_add_const_right atTop (-t) tendsto_id)).congr' ?_,
    fun h ↦ (h.comp (tendsto_atTop_add_const_right atTop t tendsto_id)).congr' ?_⟩
  · filter_upwards [eventually_ge_atTop t] with s hs
    simp only [comp_apply, id_eq, ← sub_eq_add_neg,
      ← naFlow_add θ f hcont hL (sub_nonneg.mpr hs) ht p.1 p.2, ← θ.map_add, sub_add_cancel]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp only [comp_apply, id_eq, naFlow_add θ f hcont hL hs ht p.1 p.2, θ.map_add]

/-- Positive $\Pi_t$-invariance of `fiberBasin` for `t ≥ 0`. -/
theorem mapsTo_skewProductSemiflow_fiberBasin (a : Ω → E) {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (skewProductSemiflow θ f hcont hL t)
      (fiberBasin θ f hcont hL a) (fiberBasin θ f hcont hL a) :=
  fun p hp ↦ (skewProductSemiflow_mem_fiberBasin_iff θ f hcont hL a ht p).mpr hp
end SkewProductAndBasin

section GraphAccessors
variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {θ : Flow ℝ Ω} {f : Ω → E → E} {hcont : Continuous (Function.uncurry f)}
  {L : ℝ≥0} {hL : ∀ ω, LipschitzWith L (f ω)} {a : Ω → E}

theorem IsInvariantGraph.continuous (ha : IsInvariantGraph θ f hcont hL a) : Continuous a := ha.1
theorem IsInvariantGraph.apply_flow_eq (ha : IsInvariantGraph θ f hcont hL a) {t : ℝ}
    (ht : 0 ≤ t) (ω : Ω) : a (θ t ω) = naFlow θ f hcont hL t ω (a ω) := ha.2 t ht ω
theorem IsUniformlyAttractingGraph.isInvariantGraph
    (ha : IsUniformlyAttractingGraph θ f hcont hL a) : IsInvariantGraph θ f hcont hL a := ha.1

/-- Exact skew-product invariance $\Pi_t(\mathcal{A}) = \mathcal{A}$ for $t \ge 0$. -/
theorem IsInvariantGraph.image_invariantGraphSet_eq (ha : IsInvariantGraph θ f hcont hL a) {t : ℝ}
    (ht : 0 ≤ t) :
    skewProductSemiflow θ f hcont hL t '' invariantGraphSet a = invariantGraphSet a := by
  ext ⟨ω, x⟩; simp only [mem_image, mem_invariantGraphSet_iff, Prod.exists]
  refine ⟨fun ⟨ω', _, hx', hpair⟩ ↦ ?_, fun hx ↦ ⟨θ (-t) ω, a (θ (-t) ω), rfl, ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; simpa [hx'] using (ha.apply_flow_eq ht ω').symm
  · have hθ : θ t (θ (-t) ω) = ω := by rw [← θ.map_add, add_neg_cancel, θ.map_zero_apply]
    exact Prod.ext hθ (by rw [skewProductSemiflow_snd, ← ha.apply_flow_eq ht (θ (-t) ω), hθ, hx])

/-- Every invariant graph lies inside its fiber basin. -/
theorem invariantGraphSet_subset_fiberBasin (ha : IsInvariantGraph θ f hcont hL a) :
    invariantGraphSet a ⊆ fiberBasin θ f hcont hL a := fun p hp ↦ by
  rw [mem_invariantGraphSet_iff] at hp; rw [mem_fiberBasin_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hp, ha.apply_flow_eq ht p.1, sub_self, norm_zero]
end GraphAccessors

section OpenFiberBasin
variable {Ω E : Type*} [MetricSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- Over a compact metric base `Ω`, the fiber basin of any uniformly attracting invariant graph is
open in `Ω × E`. -/
theorem IsUniformlyAttractingGraph.isOpen_fiberBasin {θ : Flow ℝ Ω} {f : Ω → E → E}
    {hcont : Continuous (Function.uncurry f)} {L : ℝ≥0} {hL : ∀ ω, LipschitzWith L (f ω)}
    {a : Ω → E} (ha : IsUniformlyAttractingGraph θ f hcont hL a) :
    IsOpen (fiberBasin θ f hcont hL a) := by
  obtain ⟨hinv, U, hU_open, hAU, hattr⟩ := ha
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_invariantGraphSet hinv.continuous).exists_thickening_subset_open hU_open hAU
  have hU_sub : U ⊆ fiberBasin θ f hcont hL a := fun q hq ↦ by
    rw [mem_fiberBasin_iff, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T, _, hT⟩ := hattr ε hε
    exact ⟨T, fun t ht ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hT t ht q hq⟩
  have hbasin_eq : fiberBasin θ f hcont hL a =
      ⋃ T : Ici (0 : ℝ), (skewProductSemiflow θ f hcont hL T.1) ⁻¹' U := by
    ext p; simp only [mem_iUnion, mem_preimage]
    refine ⟨fun hp ↦ ?_, fun ⟨T, hpU⟩ ↦
      (skewProductSemiflow_mem_fiberBasin_iff θ f hcont hL a T.2 p).mp (hU_sub hpU)⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds hδ))
    let t₀ : ℝ := max M 0
    refine ⟨⟨t₀, le_max_right _ _⟩, hthick (mem_thickening_iff.mpr ⟨(θ t₀ p.1, a (θ t₀ p.1)),
      rfl, ?_⟩)⟩
    rw [Prod.dist_eq, skewProductSemiflow_fst, skewProductSemiflow_snd, dist_self,
      max_eq_right dist_nonneg, dist_eq_norm]
    exact hM t₀ (le_max_left _ _)
  rw [hbasin_eq]
  exact isOpen_iUnion fun T ↦ hU_open.preimage
    (continuous_skewProductSemiflow_apply θ f hcont hL T.2)
end OpenFiberBasin

/-! ## 2. Nonautonomous Reachable Sets, Intensity, Uniform Fiber Margin & Autonomous Reduction -/

section ConcatHelpers
variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E]

private lemma measurePreserving_add_const_Icc (c a b : ℝ) :
    MeasurePreserving (fun τ ↦ τ + c)
      (volume.restrict (Icc a b)) (volume.restrict (Icc (a + c) (b + c))) := by
  have hpre : (fun τ : ℝ ↦ τ + c) ⁻¹' Icc (a + c) (b + c) = Icc a b := by
    ext τ; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simpa only [hpre] using (measurePreserving_add_right (volume : Measure ℝ) c).restrict_preimage
    (s := Icc (a + c) (b + c)) measurableSet_Icc

private lemma measurePreserving_sub_right_Icc (t₁ t₂ : ℝ) :
    MeasurePreserving (fun τ ↦ τ - t₁)
      (volume.restrict (Icc t₁ (t₁ + t₂))) (volume.restrict (Icc 0 t₂)) := by
  simpa only [sub_eq_add_neg, add_neg_cancel, add_neg_cancel_comm] using
    measurePreserving_add_const_Icc (-t₁) t₁ (t₁ + t₂)

private lemma aestronglyMeasurable_and_eLpNorm_glueForward {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₂ : 0 ≤ t₂) {u₁ u₂ : ℝ → E}
    (hu₁ : AEStronglyMeasurable u₁ (volume.restrict (Icc 0 t₁)))
    (hu₂ : AEStronglyMeasurable u₂ (volume.restrict (Icc 0 t₂))) :
    AEStronglyMeasurable (ODE.glueForward t₁ u₁ u₂) (volume.restrict (Icc 0 (t₁ + t₂))) ∧
      eLpNorm (ODE.glueForward t₁ u₁ u₂) ⊤ (volume.restrict (Icc 0 (t₁ + t₂))) =
        max (eLpNorm u₁ ⊤ (volume.restrict (Icc 0 t₁)))
          (eLpNorm u₂ ⊤ (volume.restrict (Icc 0 t₂))) := by
  let u := ODE.glueForward t₁ u₁ u₂
  have hunion : Icc 0 (t₁ + t₂) = Icc 0 t₁ ∪ Ioc t₁ (t₁ + t₂) := by
    ext τ; simp only [mem_Icc, mem_union, mem_Ioc]
    exact ⟨fun ⟨h0, hs⟩ ↦ (le_or_gt τ t₁).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, hs⟩),
      fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, h1.trans (le_add_of_nonneg_right ht₂)⟩)
        fun ⟨h1, hs⟩ ↦ ⟨ht₁.trans h1.le, hs⟩⟩
  have hdisj : Disjoint (Icc 0 t₁) (Ioc t₁ (t₁ + t₂)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hμ_eq : volume.restrict (Icc 0 (t₁ + t₂)) =
      volume.restrict (Icc 0 t₁) + volume.restrict (Icc t₁ (t₁ + t₂)) := by
    rw [hunion, Measure.restrict_union hdisj measurableSet_Ioc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hae₁ : u =ᵐ[volume.restrict (Icc 0 t₁)] u₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact ODE.glueForward_of_le u₁ u₂ hτ.2
  have hae₂ : u =ᵐ[volume.restrict (Icc t₁ (t₁ + t₂))] (u₂ ∘ fun τ ↦ τ - t₁) := by
    rw [← Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact ODE.glueForward_of_gt u₁ u₂ hτ.1
  have hmp := measurePreserving_sub_right_Icc t₁ t₂
  have hu_m1 : AEStronglyMeasurable u (volume.restrict (Icc 0 t₁)) := hu₁.congr hae₁.symm
  have hu_m2 : AEStronglyMeasurable u (volume.restrict (Icc t₁ (t₁ + t₂))) :=
    (hu₂.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).congr hae₂.symm
  have hu_m : AEStronglyMeasurable u (volume.restrict (Icc 0 (t₁ + t₂))) := by
    rw [hμ_eq]; exact hu_m1.add_measure hu_m2
  refine ⟨hu_m, ?_⟩
  rw [eLpNorm_exponent_top hu_m, hμ_eq, eLpNormEssSup_add_measure, ← eLpNorm_exponent_top hu_m1,
    ← eLpNorm_exponent_top hu_m2, eLpNorm_congr_ae hae₁, eLpNorm_congr_ae hae₂,
    eLpNorm_comp_measurePreserving hu₂ hmp]

private lemma glueForward_mem_admissibleControls {r t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    {u₁ u₂ : ℝ → E} (hu₁ : u₁ ∈ admissibleControls r t₁) (hu₂ : u₂ ∈ admissibleControls r t₂) :
    ODE.glueForward t₁ u₁ u₂ ∈ admissibleControls r (t₁ + t₂) := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [admissibleControls_of_neg hneg] at hu₁; exact hu₁.elim
  · rw [admissibleControls_zero, mem_singleton_iff] at hu₁ hu₂ ⊢; subst hu₁ hu₂
    ext τ; by_cases h : τ ≤ t₁ <;> simp [ODE.glueForward_def, h]
  · rw [mem_admissibleControls_of_pos hpos] at hu₁ hu₂ ⊢
    obtain ⟨hm, hnorm⟩ := aestronglyMeasurable_and_eLpNorm_glueForward ht₁ ht₂ hu₁.1 hu₂.1
    exact ⟨hm, hnorm.trans_lt (max_lt hu₁.2 hu₂.2)⟩

private lemma IsNAControlledTrajectoryOn.glue [NormedSpace ℝ E] {θ : Flow ℝ Ω} {f : Ω → E → E}
    (hcont : Continuous (Function.uncurry f)) {u₁ u₂ : ℝ → E} {ω : Ω} {x₀ : E} {t₁ t₂ : ℝ}
    {γ₁ γ₂ : ℝ → E} (hu₁ : IntegrableOn u₁ (Icc 0 t₁)) (hu₂ : IntegrableOn u₂ (Icc 0 t₂))
    (hγ₁ : IsNAControlledTrajectoryOn θ f u₁ ω x₀ t₁ γ₁)
    (hγ₂ : IsNAControlledTrajectoryOn θ f u₂ (θ t₁ ω) (γ₁ t₁) t₂ γ₂) :
    IsNAControlledTrajectoryOn θ f (ODE.glueForward t₁ u₁ u₂) ω x₀ (t₁ + t₂)
      (ODE.glueForward t₁ γ₁ γ₂) := by
  set u := ODE.glueForward t₁ u₁ u₂; set γ := ODE.glueForward t₁ γ₁ γ₂
  have ht₁ := hγ₁.nonneg; have ht₂ := hγ₂.nonneg
  have hsub_c : Continuous (fun s : ℝ ↦ s - t₁) := by fun_prop
  have hγ_cont : ContinuousOn γ (Icc 0 (t₁ + t₂)) := by
    rw [(Icc_union_Icc_eq_Icc ht₁ (le_add_of_nonneg_right ht₂)).symm,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    exact ⟨hγ₁.continuousOn.congr fun _ hs ↦ ODE.glueForward_of_le γ₁ γ₂ hs.2,
      (hγ₂.continuousOn.comp hsub_c.continuousOn
        fun _ (hs : _ ∈ Icc t₁ (t₁ + t₂)) ↦ ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩).congr
        fun _ hs ↦ ODE.glueForward_eq_right hγ₂.apply_zero hs.1⟩
  refine ⟨add_nonneg ht₁ ht₂, hγ_cont, fun s hs ↦ ?_⟩
  by_cases hle : s ≤ t₁
  · dsimp only [γ]
    rw [ODE.glueForward_of_le γ₁ γ₂ hle, hγ₁.eq_add_intervalIntegral ⟨hs.1, hle⟩]; congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le hs.1] at hτ; have hτ₁ := hτ.2.trans hle
    dsimp only [γ, u]; rw [ODE.glueForward_of_le γ₁ γ₂ hτ₁, ODE.glueForward_of_le u₁ u₂ hτ₁]
  · have hgt : t₁ < s := not_le.mp hle
    have hfγ_c : ContinuousOn (fun τ ↦ f (θ τ ω) (γ τ)) (Icc 0 (t₁ + t₂)) :=
      hcont.comp_continuousOn
        ((θ.continuous continuous_id continuous_const).continuousOn.prodMk hγ_cont)
    have hu_int1 : IntegrableOn u (Icc 0 t₁) := hu₁.congr_fun
      (fun _ hτ ↦ (ODE.glueForward_of_le u₁ u₂ hτ.2).symm) measurableSet_Icc
    have hu_int2 : IntegrableOn u (Icc t₁ s) := by
      have hsh : Integrable (u₂ ∘ fun τ ↦ τ - t₁) (volume.restrict (Icc t₁ s)) := by
        simpa only [add_sub_cancel] using
          (measurePreserving_sub_right_Icc t₁ (s - t₁)).integrable_comp_of_integrable
            (hu₂.mono_set (Icc_subset_Icc_right (by linarith [hs.2])))
      refine hsh.congr ?_
      rw [← Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact (ODE.glueForward_of_gt u₁ u₂ hτ.1).symm
    have hi₁ : IntervalIntegrable (fun τ ↦ f (θ τ ω) (γ τ) + u τ) volume 0 t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁).mpr
        ((hfγ_c.mono (Icc_subset_Icc_right (le_add_of_nonneg_right ht₂))).integrableOn_Icc.add
          hu_int1)
    have hi₂ : IntervalIntegrable (fun τ ↦ f (θ τ ω) (γ τ) + u τ) volume t₁ s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hgt.le).mpr
        ((hfγ_c.mono (Icc_subset_Icc ht₁ hs.2)).integrableOn_Icc.add hu_int2)
    have hint₁ : (∫ τ in 0..t₁, (f (θ τ ω) (γ τ) + u τ)) =
        ∫ τ in 0..t₁, (f (θ τ ω) (γ₁ τ) + u₁ τ) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
        rw [uIoc_of_le ht₁] at hτ; dsimp only [γ, u]
        rw [ODE.glueForward_of_le γ₁ γ₂ hτ.2, ODE.glueForward_of_le u₁ u₂ hτ.2])
    have hint₂ : (∫ τ in t₁..s, (f (θ τ ω) (γ τ) + u τ)) =
        ∫ σ in 0..(s - t₁), (f (θ σ (θ t₁ ω)) (γ₂ σ) + u₂ σ) := by
      calc (∫ τ in t₁..s, (f (θ τ ω) (γ τ) + u τ))
        _ = ∫ τ in t₁..s, (f (θ (τ - t₁) (θ t₁ ω)) (γ₂ (τ - t₁)) + u₂ (τ - t₁)) :=
            intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
              rw [uIoc_of_le hgt.le] at hτ; dsimp only [γ, u]
              rw [ODE.glueForward_of_gt γ₁ γ₂ hτ.1, ODE.glueForward_of_gt u₁ u₂ hτ.1,
                show θ τ ω = θ (τ - t₁) (θ t₁ ω) by rw [← θ.map_add, sub_add_cancel]])
        _ = ∫ σ in 0..(s - t₁), (f (θ σ (θ t₁ ω)) (γ₂ σ) + u₂ σ) := by
            simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
              (fun σ ↦ f (θ σ (θ t₁ ω)) (γ₂ σ) + u₂ σ) t₁ (a := t₁) (b := s)
    dsimp only [γ]
    rw [ODE.glueForward_of_gt γ₁ γ₂ hgt,
      hγ₂.eq_add_intervalIntegral ⟨sub_nonneg.mpr hgt.le, by linarith [hs.2]⟩,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hint₁, hint₂, ← add_assoc,
      ← hγ₁.eq_add_intervalIntegral ⟨ht₁, le_rfl⟩]
end ConcatHelpers

section NAReachability
variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact-time **fiber-controlled reachable set** $\mathcal{R}_r^{\mathrm{na}}(S, t)$ in `Ω × E`. -/
def naExactReachableSet (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (S : Set (Ω × E))
    (t : ℝ) : Set (Ω × E) :=
  { q | ∃ p ∈ S, ∃ u ∈ admissibleControls r t,
    ∃ γ, IsNAControlledTrajectoryOn θ f u p.1 p.2 t γ ∧ q = (θ t p.1, γ t) }
theorem naExactReachableSet_def (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (S : Set (Ω × E)) (t : ℝ) :
    naExactReachableSet θ f r S t = { q | ∃ p ∈ S, ∃ u ∈ admissibleControls r t,
      ∃ γ, IsNAControlledTrajectoryOn θ f u p.1 p.2 t γ ∧ q = (θ t p.1, γ t) } := rfl
@[simp, grind =] theorem mem_naExactReachableSet_iff {θ : Flow ℝ Ω} {f : Ω → E → E} {r : ℝ}
    {S : Set (Ω × E)} {t : ℝ} {q : Ω × E} : q ∈ naExactReachableSet θ f r S t ↔
      ∃ p ∈ S, ∃ u ∈ admissibleControls r t,
        ∃ γ, IsNAControlledTrajectoryOn θ f u p.1 p.2 t γ ∧ q = (θ t p.1, γ t) := Iff.rfl

theorem naExactReachableSet_zero (θ : Flow ℝ Ω) (f : Ω → E → E) {r : ℝ} (hr : 0 ≤ r)
    (S : Set (Ω × E)) : naExactReachableSet θ f r S 0 = S := by
  ext ⟨ω, x⟩; refine ⟨fun ⟨p, hp, _, _, _, hγ, hq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [θ.map_zero_apply, hγ.apply_zero, Prod.mk.eta] at hq; exact hq ▸ hp
  · refine ⟨(ω, x), h, 0, zero_mem_admissibleControls hr 0, fun _ ↦ x,
      ⟨le_rfl, continuousOn_const, fun s hs ↦ ?_⟩, by simp⟩
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1; simp

theorem naExactReachableSet_mono {θ : Flow ℝ Ω} {f : Ω → E → E} {r₁ r₂ : ℝ}
    {S₁ S₂ : Set (Ω × E)} (hr : r₁ ≤ r₂) (hS : S₁ ⊆ S₂) (t : ℝ) :
    naExactReachableSet θ f r₁ S₁ t ⊆ naExactReachableSet θ f r₂ S₂ t :=
  fun _ ⟨p, hp, u, hu, γ, hγ, hq⟩ ↦ ⟨p, hS hp, u, admissibleControls_mono hr t hu, γ, hγ, hq⟩

/-- Concatenation inclusion $\mathcal{R}_r^{\mathrm{na}}(\mathcal{R}_r^{\mathrm{na}}(S, t_1), t_2)
\subseteq \mathcal{R}_r^{\mathrm{na}}(S, t_1 + t_2)$ for $t_1, t_2 \ge 0$. -/
theorem naExactReachableSet_concat {θ : Flow ℝ Ω} {f : Ω → E → E}
    (hcont : Continuous (Function.uncurry f)) {r : ℝ} {S : Set (Ω × E)} {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    naExactReachableSet θ f r (naExactReachableSet θ f r S t₁) t₂ ⊆
      naExactReachableSet θ f r S (t₁ + t₂) := by
  rintro _ ⟨_, ⟨p, hp, u₁, hu₁, γ₁, hγ₁, rfl⟩, u₂, hu₂, γ₂, hγ₂, rfl⟩
  refine ⟨p, hp, ODE.glueForward t₁ u₁ u₂, glueForward_mem_admissibleControls ht₁ ht₂ hu₁ hu₂,
    ODE.glueForward t₁ γ₁ γ₂, hγ₁.glue hcont (integrableOn_of_mem_admissibleControls hu₁)
      (integrableOn_of_mem_admissibleControls hu₂) hγ₂, ?_⟩
  rw [← θ.map_add, add_comm t₂ t₁, ODE.glueForward_eq_right hγ₂.apply_zero
    (le_add_of_nonneg_right ht₂), add_sub_cancel_left]

/-- Unrestricted **fiber-controlled reachable tube** $\mathcal{P}_r^{\mathrm{na}}(S) =
\bigcup_{t \ge 0} \mathcal{R}_r^{\mathrm{na}}(S, t)$. -/
def naReachableSet (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (S : Set (Ω × E)) : Set (Ω × E) :=
  ⋃ t ≥ 0, naExactReachableSet θ f r S t
theorem naReachableSet_def (θ : Flow ℝ Ω) (f : Ω → E → E) (r : ℝ) (S : Set (Ω × E)) :
    naReachableSet θ f r S = ⋃ t ≥ 0, naExactReachableSet θ f r S t := rfl
@[simp, grind =] theorem mem_naReachableSet_iff {θ : Flow ℝ Ω} {f : Ω → E → E} {r : ℝ}
    {S : Set (Ω × E)} {q : Ω × E} :
    q ∈ naReachableSet θ f r S ↔ ∃ t ≥ 0, q ∈ naExactReachableSet θ f r S t := by
  simp [naReachableSet]

theorem subset_naReachableSet (θ : Flow ℝ Ω) (f : Ω → E → E) {r : ℝ} (hr : 0 ≤ r)
    (S : Set (Ω × E)) : S ⊆ naReachableSet θ f r S := fun _ hq ↦
  mem_naReachableSet_iff.mpr ⟨0, le_rfl, (naExactReachableSet_zero θ f hr S).symm ▸ hq⟩

theorem naReachableSet_mono {θ : Flow ℝ Ω} {f : Ω → E → E} {r₁ r₂ : ℝ} {S₁ S₂ : Set (Ω × E)}
    (hr : r₁ ≤ r₂) (hS : S₁ ⊆ S₂) : naReachableSet θ f r₁ S₁ ⊆ naReachableSet θ f r₂ S₂ :=
  iUnion₂_mono fun t _ ↦ naExactReachableSet_mono hr hS t

/-- Explicit graph formula $\mathcal{P}_r^{\mathrm{na}}(\mathcal{A}) = \{(\theta_t \omega,
\varphi_u(t, \omega, a(\omega))) : \omega \in \Omega, t \ge 0, u \in \mathcal{U}_r([0, t])\}$. -/
theorem naReachableSet_invariantGraphSet [CompleteSpace E] (θ : Flow ℝ Ω) (f : Ω → E → E)
    (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))
    (r : ℝ) (a : Ω → E) :
    naReachableSet θ f r (invariantGraphSet a) =
      { q | ∃ ω : Ω, ∃ t : ℝ, ∃ ht : 0 ≤ t, ∃ u : ℝ → E, ∃ hu : u ∈ admissibleControls r t,
        q = (θ t ω, naControlledTrajectory θ f hcont hL ht
          (integrableOn_of_mem_admissibleControls hu) ω (a ω) t) } := by
  ext q; simp only [mem_naReachableSet_iff, mem_naExactReachableSet_iff, Set.mem_ofPred]
  refine ⟨fun ⟨t, ht, p, hx, u, hu, γ, hγ, hq⟩ ↦ ?_,
    fun ⟨ω, t, ht, u, hu, hq⟩ ↦ ⟨t, ht, (ω, a ω), rfl, u, hu, _,
      isNAControlledTrajectoryOn_naControlledTrajectory θ f hcont hL ht
        (integrableOn_of_mem_admissibleControls hu) ω (a ω), hq⟩⟩
  rcases p with ⟨ω, x⟩; rw [mem_invariantGraphSet_iff] at hx; dsimp only at hx hγ hq; subst hx
  exact ⟨ω, t, ht, u, hu, hq.trans (by
    rw [eq_naControlledTrajectory θ f hcont hL ht (integrableOn_of_mem_admissibleControls hu) hγ
      ⟨ht, le_rfl⟩])⟩
end NAReachability

section NAIntensity
variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (θ : Flow ℝ Ω) (f : Ω → E → E) (hcont : Continuous (Function.uncurry f))
  {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))

/-- Extended-real **uniform nonautonomous intensity** $\mu_{\mathrm{na}}(\mathcal{A}) \in
[0, \infty]$ of `a : Ω → E`. -/
def naIntensityENNReal (a : Ω → E) : ℝ≥0∞ :=
  sSup { x : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ x = ENNReal.ofReal r ∧
    ∃ K : Set (Ω × E), CompactlyContained K (fiberBasin θ f hcont hL a) ∧
      closure (naReachableSet θ f r (invariantGraphSet a)) ⊆ K }
theorem naIntensityENNReal_def (a : Ω → E) : naIntensityENNReal θ f hcont hL a =
    sSup { x : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ x = ENNReal.ofReal r ∧
      ∃ K : Set (Ω × E), CompactlyContained K (fiberBasin θ f hcont hL a) ∧
        closure (naReachableSet θ f r (invariantGraphSet a)) ⊆ K } := rfl

/-- Real-valued **uniform nonautonomous intensity** $\mu_{\mathrm{na}}(\mathcal{A})$. -/
def naIntensity (a : Ω → E) : ℝ := (naIntensityENNReal θ f hcont hL a).toReal
theorem naIntensity_def (a : Ω → E) :
    naIntensity θ f hcont hL a = (naIntensityENNReal θ f hcont hL a).toReal := rfl
theorem naIntensity_nonneg (a : Ω → E) : 0 ≤ naIntensity θ f hcont hL a := ENNReal.toReal_nonneg
end NAIntensity

section NAIntensityBounds
variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {θ : Flow ℝ Ω} {f : Ω → E → E} {hcont : Continuous (Function.uncurry f)}
  {L : ℝ≥0} {hL : ∀ ω, LipschitzWith L (f ω)} {a : Ω → E}

theorem ofReal_le_naIntensityENNReal {r : ℝ} (hr : 0 ≤ r)
    (hadm : ∃ K : Set (Ω × E), CompactlyContained K (fiberBasin θ f hcont hL a) ∧
      closure (naReachableSet θ f r (invariantGraphSet a)) ⊆ K) :
    ENNReal.ofReal r ≤ naIntensityENNReal θ f hcont hL a := le_sSup ⟨r, hr, rfl, hadm⟩

theorem le_naIntensity_of_admissible {r : ℝ} (hr : 0 ≤ r)
    (hfin : naIntensityENNReal θ f hcont hL a ≠ ⊤)
    (hadm : ∃ K : Set (Ω × E), CompactlyContained K (fiberBasin θ f hcont hL a) ∧
      closure (naReachableSet θ f r (invariantGraphSet a)) ⊆ K) :
    r ≤ naIntensity θ f hcont hL a :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_le_naIntensityENNReal hr hadm)

theorem admissible_of_lt_naIntensityENNReal {r : ℝ} (hr : 0 ≤ r)
    (hlt : ENNReal.ofReal r < naIntensityENNReal θ f hcont hL a) :
    ∃ K : Set (Ω × E), CompactlyContained K (fiberBasin θ f hcont hL a) ∧
      closure (naReachableSet θ f r (invariantGraphSet a)) ⊆ K := by
  obtain ⟨_, ⟨r', _, rfl, K, hK, hsub⟩, hrr'⟩ := lt_sSup_iff.mp hlt
  exact ⟨K, hK, (closure_mono (naReachableSet_mono
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mp hrr').le) Subset.rfl)).trans hsub⟩

theorem admissible_of_lt_naIntensity {r : ℝ} (hr : 0 ≤ r) (hlt : r < naIntensity θ f hcont hL a) :
    ∃ K : Set (Ω × E), CompactlyContained K (fiberBasin θ f hcont hL a) ∧
      closure (naReachableSet θ f r (invariantGraphSet a)) ⊆ K := by
  have hne : naIntensityENNReal θ f hcont hL a ≠ ⊤ := fun htop ↦ by
    rw [naIntensity_def, htop, ENNReal.toReal_top] at hlt; linarith
  exact admissible_of_lt_naIntensityENNReal hr ((ENNReal.ofReal_lt_iff_lt_toReal hr hne).mpr hlt)
end NAIntensityBounds

section UniformMarginAndAutonomousReduction
variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Uniform fiber margin property**: if `K` is compactly contained in `fiberBasin`, there exists
`δ > 0` separating every fiber section $K_\omega$ from $E \setminus
\mathcal{B}_\omega(\mathcal{A})$ uniformly across all $\omega \in \Omega$. -/
theorem exists_pos_fiber_margin_of_compactlyContained [MetricSpace Ω] {θ : Flow ℝ Ω}
    {f : Ω → E → E} {hcont : Continuous (Function.uncurry f)} {L : ℝ≥0}
    {hL : ∀ ω, LipschitzWith L (f ω)} {a : Ω → E} {K : Set (Ω × E)}
    (hK : CompactlyContained K (fiberBasin θ f hcont hL a)) :
    ∃ δ > 0, ∀ ω : Ω, ∀ x : E, (ω, x) ∈ K →
      ∀ y ∉ fiberBasinAt θ f hcont hL a ω, δ ≤ ‖x - y‖ := by
  obtain ⟨δ, hδ, hthick⟩ :=
    hK.isCompact.exists_thickening_subset_open isOpen_interior hK.subset_interior
  refine ⟨δ, hδ, fun ω x hxK y hy ↦ le_of_not_gt fun hlt ↦ hy ?_⟩
  rw [mem_fiberBasinAt_iff]
  refine interior_subset (hthick (mem_thickening_iff.mpr ⟨(ω, x), hxK, ?_⟩))
  rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Continuity of `Function.uncurry (fun _ : Ω ↦ f₀)` for any continuous `f₀ : E → E`. -/
theorem continuous_uncurry_const [TopologicalSpace Ω] {f₀ : E → E} (hf₀ : Continuous f₀) :
    Continuous (Function.uncurry (fun _ : Ω ↦ f₀)) :=
  hf₀.comp continuous_snd

private lemma naFlow_const_eq [TopologicalSpace Ω] (θ : Flow ℝ Ω) {f₀ : E → E} {L : ℝ≥0}
    (hf₀ : LipschitzWith L f₀) (t : ℝ) (ω : Ω) (x : E) :
    naFlow θ (fun _ ↦ f₀) (continuous_uncurry_const hf₀.continuous) (fun _ ↦ hf₀) t ω x =
      forwardFlow f₀ t x := by
  rcases le_or_gt t 0 with ht | ht
  · rw [naFlow_of_nonpos _ _ _ _ ht, forwardFlow_of_nonpos _ ht]
  · have hfc := isForwardComplete_of_lipschitzWith hf₀
    have hsol : IsNAControlledTrajectoryOn θ (fun _ ↦ f₀) 0 ω x t (fun s ↦ forwardFlow f₀ s x) :=
      ⟨ht.le, (continuousOn_forwardFlow_time hfc x).mono Icc_subset_Ici_self, fun s hs ↦ by
        simpa using forwardFlow_eq_add_intervalIntegral hf₀.locallyLipschitz hfc hs.1 x⟩
    exact (naFlow_eq_naControlledTrajectory_zero θ _ _ (fun _ ↦ hf₀) ht.le ω x ⟨ht.le, le_rfl⟩)
      |>.trans (eq_naControlledTrajectory θ _ _ (fun _ ↦ hf₀) ht.le integrableOn_zero hsol
        ⟨ht.le, le_rfl⟩).symm

/-- For an $\omega$-independent field `f₀` and constant graph `x₀`, `fiberBasin` equals
`univ ×ˢ basin f₀ {x₀}`. -/
theorem fiberBasin_const_eq [TopologicalSpace Ω] (θ : Flow ℝ Ω) {f₀ : E → E} {L : ℝ≥0}
    (hf₀ : LipschitzWith L f₀) (x₀ : E) :
    fiberBasin θ (fun _ ↦ f₀) (continuous_uncurry_const hf₀.continuous) (fun _ ↦ hf₀)
        (fun _ ↦ x₀) = univ ×ˢ basin f₀ {x₀} := by
  ext ⟨ω, x⟩; simp [naFlow_const_eq θ hf₀, dist_eq_norm]

/-- Any equilibrium `f₀ x₀ = 0` defines a constant invariant graph `ω ↦ x₀`. -/
theorem isInvariantGraph_const_of_eq_zero [TopologicalSpace Ω] (θ : Flow ℝ Ω) {f₀ : E → E}
    {L : ℝ≥0} (hf₀ : LipschitzWith L f₀) {x₀ : E} (hx : f₀ x₀ = 0) :
    IsInvariantGraph θ (fun _ ↦ f₀) (continuous_uncurry_const hf₀.continuous) (fun _ ↦ hf₀)
      (fun _ ↦ x₀) :=
  ⟨continuous_const, fun t ht _ ↦ by
    rw [naFlow_const_eq θ hf₀]
    have hsol : ODE.IsGlobalForwardODESol f₀ univ x₀ (fun _ ↦ x₀) :=
      ⟨rfl, fun _ _ ↦ trivial, fun s _ ↦ by simpa [hx] using hasDerivWithinAt_const s (Ici 0) x₀⟩
    exact eq_forwardFlow_of_isGlobalForwardODESol hf₀.locallyLipschitz hsol ht⟩

/-- Over a nonempty compact base `(Ω, θ)`, a constant equilibrium graph `ω ↦ x₀` is uniformly
attracting if and only if `{x₀}` attracts an open neighborhood in `E` uniformly in time. -/
theorem isUniformlyAttractingGraph_const_iff [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    (θ : Flow ℝ Ω) {f₀ : E → E} {L : ℝ≥0} (hf₀ : LipschitzWith L f₀) {x₀ : E} (hx : f₀ x₀ = 0) :
    IsUniformlyAttractingGraph θ (fun _ ↦ f₀) (continuous_uncurry_const hf₀.continuous)
        (fun _ ↦ hf₀) (fun _ ↦ x₀) ↔
      ∃ U₀ : Set E, IsOpen U₀ ∧ x₀ ∈ U₀ ∧
        ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ y ∈ U₀, ‖forwardFlow f₀ t y - x₀‖ < ε := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  refine ⟨fun ⟨_, U, hUo, hAU, hattr⟩ ↦ ?_, fun ⟨U₀, hU₀, hxU₀, hattr⟩ ↦
    ⟨isInvariantGraph_const_of_eq_zero θ hf₀ hx, univ ×ˢ U₀, isOpen_univ.prod hU₀,
      fun _ hp ↦ ⟨trivial, (mem_invariantGraphSet_iff.mp hp).symm ▸ hxU₀⟩,
      fun ε hε ↦ let ⟨T, hT, h⟩ := hattr ε hε; ⟨T, hT, fun t ht p hp ↦ by
        rw [naFlow_const_eq θ hf₀]; exact h t ht p.2 hp.2⟩⟩⟩
  obtain ⟨_, U₀, -, hU₀_open, h_univ, hxU₀, hsub⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := x₀)) hUo fun p hp ↦ hAU (by simpa using hp.2)
  refine ⟨U₀, hU₀_open, hxU₀ rfl, fun ε hε ↦ ?_⟩
  obtain ⟨T, hT, h⟩ := hattr ε hε
  exact ⟨T, hT, fun t ht y hy ↦ by
    simpa [naFlow_const_eq θ hf₀] using h t ht (ω₀, y) (hsub ⟨h_univ (mem_univ ω₀), hy⟩)⟩

/-- **Autonomous reduction**: over any nonempty compact base flow `(Ω, θ)`, the nonautonomous
intensity of `ω ↦ x₀` for an $\omega$-independent `L`-Lipschitz field `f₀` equals
`continuousIntensityENNReal f₀ {x₀}`. -/
theorem naIntensityENNReal_const_eq [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    (θ : Flow ℝ Ω) {f₀ : E → E} {L : ℝ≥0} (hf₀ : LipschitzWith L f₀) (x₀ : E) :
    naIntensityENNReal θ (fun _ ↦ f₀) (continuous_uncurry_const hf₀.continuous) (fun _ ↦ hf₀)
      (fun _ ↦ x₀) = continuousIntensityENNReal f₀ {x₀} := by
  have hreach : ∀ r : ℝ, naReachableSet θ (fun _ ↦ f₀) r (invariantGraphSet (fun _ : Ω ↦ x₀)) =
      univ ×ˢ reachableSet f₀ r {x₀} := fun r ↦ by
    ext ⟨ω, y⟩; simp only [mem_naReachableSet_iff, mem_naExactReachableSet_iff, mem_prod, mem_univ,
      true_and, mem_reachableSet_iff, mem_exactReachableSet_iff, mem_singleton_iff,
      isNAControlledTrajectoryOn_iff, isControlledTrajectoryOn_iff]
    exact ⟨fun ⟨t, ht, p, hp, u, hu, γ, hγ, hq⟩ ↦
      ⟨t, ht, x₀, rfl, u, hu, γ, (mem_invariantGraphSet_iff.mp hp) ▸ hγ, (Prod.mk.inj hq).2.symm⟩,
      fun ⟨t, ht, _, rfl, u, hu, γ, hγ, hy⟩ ↦ ⟨t, ht, (θ (-t) ω, x₀), rfl, u, hu, γ, hγ,
        Prod.ext (by rw [← θ.map_add, add_neg_cancel, θ.map_zero_apply]) hy.symm⟩⟩
  rw [naIntensityENNReal_def, continuousIntensityENNReal_def]
  congr 1; ext z; refine exists_congr fun r ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [fiberBasin_const_eq θ hf₀ x₀, hreach r, closure_prod_eq, closure_univ]
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  refine ⟨fun ⟨K, hK, hsub⟩ ↦ ⟨Prod.snd '' K, ⟨hK.isCompact.image continuous_snd, ?_⟩,
      fun y hy ↦ ⟨(ω₀, y), hsub ⟨trivial, hy⟩, rfl⟩⟩,
    fun ⟨K₀, hK₀, hsub₀⟩ ↦ ⟨univ ×ˢ K₀, ⟨isCompact_univ.prod hK₀.isCompact, ?_⟩,
      prod_mono Subset.rfl hsub₀⟩⟩
  · rintro _ ⟨p, hpK, rfl⟩
    have hp_int := hK.subset_interior hpK
    rw [interior_prod_eq, interior_univ, mem_prod] at hp_int; exact hp_int.2
  · rw [interior_prod_eq, interior_univ]; exact prod_mono Subset.rfl hK₀.subset_interior

/-- Real-valued autonomous reduction $\mu_{\mathrm{na}}(\Omega \times \{x_0\}) = \mu(\{x_0\})$. -/
theorem naIntensity_const_eq [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    (θ : Flow ℝ Ω) {f₀ : E → E} {L : ℝ≥0} (hf₀ : LipschitzWith L f₀) (x₀ : E) :
    naIntensity θ (fun _ ↦ f₀) (continuous_uncurry_const hf₀.continuous) (fun _ ↦ hf₀)
        (fun _ ↦ x₀) = continuousIntensity f₀ {x₀} :=
  congrArg ENNReal.toReal (naIntensityENNReal_const_eq θ hf₀ x₀)
end UniformMarginAndAutonomousReduction

/-! ## 3. Sampled Nonautonomous Intensity, Time Alignment, and Uniform Sampling Theorem -/

section SampledNAIntensity
variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (θ : Flow ℝ Ω) (f : Ω → E → E) (hcont : Continuous (Function.uncurry f))
  {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))

/-- Recursive **discrete fiberwise exact-step reachable set** for $F_h(\omega, x) =
(\theta_h \omega, \varphi(h, \omega, x))$. -/
def naDiscreteExactReachable (ε h : ℝ) (S : Set (Ω × E)) : ℕ → Set (Ω × E)
  | 0 => S
  | k + 1 => if 0 < ε then
      { q | ∃ p ∈ naDiscreteExactReachable ε h S k,
        q.1 = θ h p.1 ∧ ‖q.2 - naFlow θ f hcont hL h p.1 p.2‖ < ε }
    else if ε = 0 then skewProductSemiflow θ f hcont hL h '' naDiscreteExactReachable ε h S k
    else ∅
@[simp, grind =] theorem naDiscreteExactReachable_zero (ε h : ℝ) (S : Set (Ω × E)) :
    naDiscreteExactReachable θ f hcont hL ε h S 0 = S := rfl
theorem naDiscreteExactReachable_succ_of_pos {ε : ℝ} (hε : 0 < ε) (h : ℝ) (S : Set (Ω × E))
    (k : ℕ) : naDiscreteExactReachable θ f hcont hL ε h S (k + 1) =
      { q | ∃ p ∈ naDiscreteExactReachable θ f hcont hL ε h S k,
        q.1 = θ h p.1 ∧ ‖q.2 - naFlow θ f hcont hL h p.1 p.2‖ < ε } := by
  simp [naDiscreteExactReachable, hε]
@[simp, grind =] theorem naDiscreteExactReachable_succ_zero (h : ℝ) (S : Set (Ω × E)) (k : ℕ) :
    naDiscreteExactReachable θ f hcont hL 0 h S (k + 1) =
      skewProductSemiflow θ f hcont hL h '' naDiscreteExactReachable θ f hcont hL 0 h S k := by
  simp [naDiscreteExactReachable]
theorem naDiscreteExactReachable_succ_of_neg {ε : ℝ} (hε : ε < 0) (h : ℝ) (S : Set (Ω × E))
    (k : ℕ) : naDiscreteExactReachable θ f hcont hL ε h S (k + 1) = ∅ := by
  simp [naDiscreteExactReachable, not_lt_of_gt hε, hε.ne]

/-- Unrestricted **sampled nonautonomous reachable set**
$\mathcal{P}_{\varepsilon, h}^{\mathrm{na}, d}(S)$. -/
def naDiscreteReachableSet (ε h : ℝ) (S : Set (Ω × E)) : Set (Ω × E) :=
  ⋃ k : ℕ, naDiscreteExactReachable θ f hcont hL ε h S k
theorem naDiscreteReachableSet_def (ε h : ℝ) (S : Set (Ω × E)) :
    naDiscreteReachableSet θ f hcont hL ε h S =
      ⋃ k : ℕ, naDiscreteExactReachable θ f hcont hL ε h S k := rfl
@[simp, grind =] theorem mem_naDiscreteReachableSet_iff {ε h : ℝ} {S : Set (Ω × E)} {q : Ω × E} :
    q ∈ naDiscreteReachableSet θ f hcont hL ε h S ↔
      ∃ k : ℕ, q ∈ naDiscreteExactReachable θ f hcont hL ε h S k := mem_iUnion

/-- Extended-real **sampled nonautonomous intensity** $\mu_{\mathrm{na}, h}(\mathcal{A}) \in
[0, \infty]$. -/
def naSampledIntensityENNReal (h : ℝ) (a : Ω → E) : ℝ≥0∞ :=
  sSup { x : ℝ≥0∞ | ∃ ε : ℝ, 0 ≤ ε ∧ x = ENNReal.ofReal ε ∧
    ∃ K : Set (Ω × E), CompactlyContained K (fiberBasin θ f hcont hL a) ∧
      closure (naDiscreteReachableSet θ f hcont hL ε h (invariantGraphSet a)) ⊆ K }
theorem naSampledIntensityENNReal_def (h : ℝ) (a : Ω → E) :
    naSampledIntensityENNReal θ f hcont hL h a =
      sSup { x : ℝ≥0∞ | ∃ ε : ℝ, 0 ≤ ε ∧ x = ENNReal.ofReal ε ∧
        ∃ K : Set (Ω × E), CompactlyContained K (fiberBasin θ f hcont hL a) ∧
          closure (naDiscreteReachableSet θ f hcont hL ε h (invariantGraphSet a)) ⊆ K } := rfl

/-- Real-valued **sampled nonautonomous intensity** $\mu_{\mathrm{na}, h}(\mathcal{A})$. -/
def naSampledIntensity (h : ℝ) (a : Ω → E) : ℝ :=
  (naSampledIntensityENNReal θ f hcont hL h a).toReal
theorem naSampledIntensity_def (h : ℝ) (a : Ω → E) :
    naSampledIntensity θ f hcont hL h a = (naSampledIntensityENNReal θ f hcont hL h a).toReal := rfl
theorem naSampledIntensity_nonneg (h : ℝ) (a : Ω → E) :
    0 ≤ naSampledIntensity θ f hcont hL h a := ENNReal.toReal_nonneg
end SampledNAIntensity

section MutualInclusionsAndSampling
variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {θ : Flow ℝ Ω} {f : Ω → E → E} {hcont : Continuous (Function.uncurry f)}
  {L : ℝ≥0} {hL : ∀ ω, LipschitzWith L (f ω)}

theorem naDiscreteExactReachable_mono {ε₁ ε₂ h : ℝ} {S₁ S₂ : Set (Ω × E)} (hε : ε₁ ≤ ε₂)
    (hS : S₁ ⊆ S₂) (k : ℕ) : naDiscreteExactReachable θ f hcont hL ε₁ h S₁ k ⊆
      naDiscreteExactReachable θ f hcont hL ε₂ h S₂ k := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    rcases lt_trichotomy ε₁ 0 with hneg | rfl | hpos
    · rw [naDiscreteExactReachable_succ_of_neg θ f hcont hL hneg]; exact empty_subset _
    · rw [naDiscreteExactReachable_succ_zero]
      rcases hε.eq_or_lt with rfl | hpos₂
      · rw [naDiscreteExactReachable_succ_zero]; exact image_mono ih
      · rw [naDiscreteExactReachable_succ_of_pos θ f hcont hL hpos₂]
        rintro _ ⟨p, hp, rfl⟩; exact ⟨p, ih hp, rfl, by simp [hpos₂]⟩
    · rw [naDiscreteExactReachable_succ_of_pos θ f hcont hL hpos,
        naDiscreteExactReachable_succ_of_pos θ f hcont hL (hpos.trans_le hε)]
      exact fun _ ⟨p, hp, h1, h2⟩ ↦ ⟨p, ih hp, h1, h2.trans_le hε⟩

theorem naDiscreteReachableSet_mono {ε₁ ε₂ h : ℝ} {S₁ S₂ : Set (Ω × E)} (hε : ε₁ ≤ ε₂)
    (hS : S₁ ⊆ S₂) : naDiscreteReachableSet θ f hcont hL ε₁ h S₁ ⊆
      naDiscreteReachableSet θ f hcont hL ε₂ h S₂ :=
  iUnion_mono fun k ↦ naDiscreteExactReachable_mono hε hS k

theorem ofReal_le_naSampledIntensityENNReal {h : ℝ} {a : Ω → E} {ε : ℝ} (hε : 0 ≤ ε)
    (hadm : ∃ K : Set (Ω × E), CompactlyContained K (fiberBasin θ f hcont hL a) ∧
      closure (naDiscreteReachableSet θ f hcont hL ε h (invariantGraphSet a)) ⊆ K) :
    ENNReal.ofReal ε ≤ naSampledIntensityENNReal θ f hcont hL h a := le_sSup ⟨ε, hε, rfl, hadm⟩

private lemma naDiscreteStep_mem_naExactReachableSet {ε h : ℝ} (hh : 0 < h) (hε : 0 < ε)
    {S : Set (Ω × E)} {p q : Ω × E} (hp : p ∈ S) (hq₁ : q.1 = θ h p.1)
    (hq₂ : ‖q.2 - naFlow θ f hcont hL h p.1 p.2‖ < ε) :
    q ∈ naExactReachableSet θ f (betaStep L h ε) S h := by
  let e : E := q.2 - naFlow θ f hcont hL h p.1 p.2
  let γ₀ : ℝ → E := fun s ↦ naFlow θ f hcont hL s p.1 p.2
  let γ : ℝ → E := fun s ↦ γ₀ s + (s / h) • e
  let u : ℝ → E := fun s ↦ f (θ s p.1) (γ₀ s) - f (θ s p.1) (γ s) + (1 / h) • e
  have hγ₀_sol := isNAControlledTrajectoryOn_zero_naFlow θ f hcont hL hh.le p.1 p.2
  have hγ_c : ContinuousOn γ (Icc 0 h) :=
    hγ₀_sol.continuousOn.add (((continuous_id.div_const h).smul continuous_const).continuousOn)
  have hfγ₀_c : ContinuousOn (fun s ↦ f (θ s p.1) (γ₀ s)) (Icc 0 h) := hcont.comp_continuousOn
    ((θ.continuous continuous_id continuous_const).continuousOn.prodMk hγ₀_sol.continuousOn)
  have hfγ_c : ContinuousOn (fun s ↦ f (θ s p.1) (γ s)) (Icc 0 h) := hcont.comp_continuousOn
    ((θ.continuous continuous_id continuous_const).continuousOn.prodMk hγ_c)
  have hu_m : AEStronglyMeasurable u (volume.restrict (Icc 0 h)) :=
    ((hfγ₀_c.sub hfγ_c).add continuousOn_const).aestronglyMeasurable measurableSet_Icc
  have hu_bd : ∀ᵐ s ∂volume.restrict (Icc 0 h), ‖u s‖ ≤ betaStep L h ‖e‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsh : ‖(s / h) • e‖ ≤ ‖e‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 hh.le)]
      exact mul_le_of_le_one_left (norm_nonneg e) ((div_le_one hh).mpr hs.2)
    have hlip₀ : ‖f (θ s p.1) (γ₀ s) - f (θ s p.1) (γ s)‖ ≤ (L : ℝ) * ‖γ₀ s - γ s‖ := by
      simpa [dist_eq_norm] using (hL (θ s p.1)).dist_le_mul (γ₀ s) (γ s)
    have hlip : ‖f (θ s p.1) (γ₀ s) - f (θ s p.1) (γ s)‖ ≤ (L : ℝ) * ‖e‖ :=
      hlip₀.trans (by simp only [γ, sub_add_cancel_left, norm_neg]
                      exact mul_le_mul_of_nonneg_left hsh L.coe_nonneg)
    have h1h : ‖(1 / h) • e‖ = (1 / h) * ‖e‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (norm_add_le _ _).trans ((add_le_add hlip h1h.le).trans_eq (by rw [betaStep_def]; ring))
  have hbp : 0 < betaStep L h ε := betaStep_pos L.coe_nonneg hh hε
  have hu_adm : u ∈ admissibleControls (betaStep L h ε) h :=
    (mem_admissibleControls_of_pos hbp).mpr ⟨hu_m, (eLpNorm_exponent_top hu_m).trans_lt
      ((eLpNormEssSup_le_of_ae_bound hu_bd).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hbp).mpr (betaStep_strictMono L.coe_nonneg hh hq₂)))⟩
  refine ⟨p, hp, u, hu_adm, γ, ⟨hh.le, hγ_c, fun s hs ↦ ?_⟩, ?_⟩
  · simp_rw [show ∀ τ, f (θ τ p.1) (γ τ) + u τ = f (θ τ p.1) (γ₀ τ) + (1 / h) • e from fun _ ↦ by
      dsimp only [u]; abel]
    rw [intervalIntegral.integral_add (ContinuousOn.intervalIntegrable
        (hfγ₀_c.mono (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2))) intervalIntegrable_const,
      ← add_assoc, ← naFlow_eq_add_intervalIntegral θ f hcont hL hs.1 p.1 p.2,
      intervalIntegral.integral_const, sub_zero, smul_smul]
    dsimp only [γ, γ₀]; congr 2; ring
  · exact Prod.ext hq₁ (by dsimp only [γ, γ₀, e]; rw [div_self hh.ne', one_smul, add_sub_cancel])

/-- **Discrete-to-continuous reachability inclusion**: for `h > 0` and `ε > 0`, every sampled
fiberwise `ε`-reachable state lies in `naReachableSet θ f (betaStep L h ε) S`. -/
theorem naDiscreteReachableSet_subset_naReachableSet (θ : Flow ℝ Ω) (f : Ω → E → E)
    (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))
    {ε h : ℝ} (hh : 0 < h) (hε : 0 < ε) (S : Set (Ω × E)) :
    naDiscreteReachableSet θ f hcont hL ε h S ⊆ naReachableSet θ f (betaStep L h ε) S := by
  have hstep : ∀ k : ℕ, naDiscreteExactReachable θ f hcont hL ε h S k ⊆
      naExactReachableSet θ f (betaStep L h ε) S (k * h) := fun k ↦ by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul,
        naExactReachableSet_zero θ f (betaStep_nonneg L.coe_nonneg hh hε.le) S]
      exact Subset.rfl
    | succ k ih =>
      rw [naDiscreteExactReachable_succ_of_pos θ f hcont hL hε]
      rintro q ⟨p, hp, hq₁, hq₂⟩
      simpa [add_mul, one_mul] using naExactReachableSet_concat hcont
        (mul_nonneg k.cast_nonneg hh.le) hh.le
        (naDiscreteStep_mem_naExactReachableSet (hcont := hcont) (hL := hL) hh hε (ih hp) hq₁ hq₂)
  exact iUnion_subset fun k _ hq ↦
    mem_naReachableSet_iff.mpr ⟨k * h, mul_nonneg k.cast_nonneg hh.le, hstep k hq⟩

/-- **One-step nonautonomous Grönwall bound**: for `h > 0`, `r > 0`, and `u ∈ admissibleControls r
h`, the controlled fiber endpoint deviates from `naFlow` by strictly less than `alphaStep L h r`. -/
theorem norm_naControlledTrajectory_sub_naFlow_lt (θ : Flow ℝ Ω) (f : Ω → E → E)
    (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))
    {h r : ℝ} (hh : 0 < h) (hr : 0 < r) {u : ℝ → E} (hu : u ∈ admissibleControls r h)
    (ω : Ω) (x : E) :
    ‖naControlledTrajectory θ f hcont hL hh.le (integrableOn_of_mem_admissibleControls hu) ω x h -
      naFlow θ f hcont hL h ω x‖ < alphaStep L h r := by
  obtain ⟨r', ⟨hr'0, hr'lt⟩, hu_ae⟩ := exists_lt_ae_norm_le_of_mem_admissibleControls hr hu
  let hu_int := integrableOn_of_mem_admissibleControls hu
  let γ := naControlledTrajectory θ f hcont hL hh.le hu_int ω x
  let γ₀ : ℝ → E := fun s ↦ naFlow θ f hcont hL s ω x
  have hγ := isNAControlledTrajectoryOn_naControlledTrajectory θ f hcont hL hh.le hu_int ω x
  have hγ₀ := isNAControlledTrajectoryOn_zero_naFlow θ f hcont hL hh.le ω x
  let w : ℝ → ℝ := fun s ↦ ‖γ s - γ₀ s‖
  have hw_c : ContinuousOn w (Icc 0 h) := (hγ.continuousOn.sub hγ₀.continuousOn).norm
  have hw_le : ∀ s ∈ Icc 0 h, w s ≤ (∫ τ in 0..s, (L : ℝ) * w τ) + r' * s := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 h := Icc_subset_Icc_right hs.2
    have hi_γ : IntervalIntegrable (fun τ ↦ f (θ τ ω) (γ τ) + u τ) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (((hcont.comp_continuousOn ((θ.continuous continuous_id continuous_const).continuousOn
          |>.prodMk hγ.continuousOn)).integrableOn_Icc.add hu_int).mono_set hsub)
    have hi_γ₀ : IntervalIntegrable (fun τ ↦ f (θ τ ω) (γ₀ τ)) volume 0 s :=
      ContinuousOn.intervalIntegrable ((hcont.comp_continuousOn ((θ.continuous continuous_id
        continuous_const).continuousOn.prodMk hγ₀.continuousOn)).mono (uIcc_of_le hs.1 ▸ hsub))
    have hi_w : IntervalIntegrable (fun τ ↦ (L : ℝ) * w τ) volume 0 s :=
      ContinuousOn.intervalIntegrable ((continuousOn_const.mul hw_c).mono (uIcc_of_le hs.1 ▸ hsub))
    have hpt : ∀ᵐ τ, τ ∈ Ioc 0 s →
        ‖(f (θ τ ω) (γ τ) + u τ) - f (θ τ ω) (γ₀ τ)‖ ≤ (L : ℝ) * w τ + r' := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ae] with τ hτu hτs
      rw [show (f (θ τ ω) (γ τ) + u τ) - f (θ τ ω) (γ₀ τ) =
        (f (θ τ ω) (γ τ) - f (θ τ ω) (γ₀ τ)) + u τ by abel]
      exact (norm_add_le _ _).trans (add_le_add
        (by simpa [w, dist_eq_norm] using (hL (θ τ ω)).dist_le_mul (γ τ) (γ₀ τ))
        (hτu ⟨hτs.1.le, hτs.2.trans hs.2⟩))
    dsimp only [w, γ, γ₀]; rw [hγ.eq_add_intervalIntegral hs,
      naFlow_eq_add_intervalIntegral θ f hcont hL hs.1 ω x, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hi_γ hi_γ₀]
    refine (intervalIntegral.norm_integral_le_of_norm_le hs.1 hpt
      (hi_w.add intervalIntegrable_const)).trans_eq ?_
    rw [intervalIntegral.integral_add hi_w intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s r']
  let g : ℝ → ℝ := gronwallBound 0 (L : ℝ) r'
  have hg_c : Continuous g := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_gronwallBound 0 (L : ℝ) r' s).continuousAt
  have hg_eq (s : ℝ) : g s = (∫ τ in 0..s, (L : ℝ) * g τ) + r' * s := by
    have hLg_i : IntervalIntegrable (fun τ ↦ (L : ℝ) * g τ) volume 0 s :=
      (continuous_const.mul hg_c).intervalIntegrable 0 s
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_gronwallBound 0 (L : ℝ) r' τ) (hLg_i.add intervalIntegrable_const)
    rw [gronwallBound_x0, sub_zero, intervalIntegral.integral_add hLg_i intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s r'] at hftc
    exact hftc.symm
  let z : ℝ → ℝ := fun s ↦ max (w s - g s) 0
  have hz_c : ContinuousOn z (Icc 0 h) :=
    continuous_max.comp_continuousOn ((hw_c.sub hg_c.continuousOn).prodMk continuousOn_const)
  have hz_gr : ∀ s ∈ Icc 0 h, z s ≤ 0 + ∫ τ in 0..s, (L : ℝ) * z τ := fun s hs ↦ by
    rw [zero_add]
    refine max_le ?_ (intervalIntegral.integral_nonneg hs.1 fun τ _ ↦
      mul_nonneg L.coe_nonneg (le_max_right _ _))
    have hi_w : IntervalIntegrable (fun τ ↦ (L : ℝ) * w τ) volume 0 s :=
      ContinuousOn.intervalIntegrable ((continuousOn_const.mul hw_c).mono
        (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2))
    have hi_g : IntervalIntegrable (fun τ ↦ (L : ℝ) * g τ) volume 0 s :=
      (continuous_const.mul hg_c).intervalIntegrable 0 s
    have hi_z : IntervalIntegrable (fun τ ↦ (L : ℝ) * z τ) volume 0 s :=
      ContinuousOn.intervalIntegrable ((continuousOn_const.mul hz_c).mono
        (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2))
    calc w s - g s
      _ ≤ ((∫ τ in 0..s, (L : ℝ) * w τ) + r' * s) - ((∫ τ in 0..s, (L : ℝ) * g τ) + r' * s) :=
          sub_le_sub (hw_le s hs) (hg_eq s).ge
      _ = ∫ τ in 0..s, ((L : ℝ) * w τ - (L : ℝ) * g τ) := by
          rw [add_sub_add_right_eq_sub, intervalIntegral.integral_sub hi_w hi_g]
      _ ≤ ∫ τ in 0..s, (L : ℝ) * z τ := intervalIntegral.integral_mono_on hs.1 (hi_w.sub hi_g) hi_z
          fun τ _ ↦ by
            rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) L.coe_nonneg
  have hz_zero : z h ≤ 0 := by
    simpa using ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hz_c
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      (Eventually.of_forall fun _ ↦ L.coe_nonneg) hz_gr h ⟨hh.le, le_rfl⟩
  have hw_le_g : w h ≤ g h := sub_nonpos.mp ((le_max_left _ _).trans hz_zero)
  have hg_alpha : g h = alphaStep L h r' := by
    by_cases hL0 : (L : ℝ) = 0 <;> simp [g, gronwallBound, alphaStep_def, hL0, div_mul_eq_mul_div]
  exact (hw_le_g.trans_eq hg_alpha).trans_lt (alphaStep_strictMono L.coe_nonneg hh hr'lt)

/-- **Nonautonomous time alignment**: any fiber endpoint $\varphi_u(T, \omega, a(\omega))$ (`T ≥ 0`,
`u ∈ admissibleControls r T`, `r > 0`) from an invariant graph is realized at `N * h` from a
backward-shifted base phase `ω_minus` under `u_hat` with identical $L^\infty$ norm. -/
theorem exists_aligned_naControlledTrajectory {a : Ω → E} (ha : IsInvariantGraph θ f hcont hL a)
    {h T r : ℝ} (hh : 0 < h) (hT : 0 ≤ T) (hr : 0 < r) (ω : Ω) {u : ℝ → E}
    (hu : u ∈ admissibleControls r T) :
    ∃ (N : ℕ) (ω_minus : Ω) (u_hat : ℝ → E) (hu_hat : u_hat ∈ admissibleControls r (N * h)),
      θ (N * h) ω_minus = θ T ω ∧
        naControlledTrajectory θ f hcont hL (mul_nonneg N.cast_nonneg hh.le)
          (integrableOn_of_mem_admissibleControls hu_hat) ω_minus (a ω_minus) (N * h) =
          naControlledTrajectory θ f hcont hL hT (integrableOn_of_mem_admissibleControls hu)
            ω (a ω) T ∧
        eLpNorm u_hat ⊤ (volume.restrict (Icc 0 (N * h))) =
          eLpNorm u ⊤ (volume.restrict (Icc 0 T)) := by
  let N : ℕ := ⌈T / h⌉₊; let δ : ℝ := (N : ℝ) * h - T
  have hδ : 0 ≤ δ := sub_nonneg.mpr ((div_le_iff₀ hh).mp (Nat.le_ceil (T / h)))
  have hsum : δ + T = (N : ℝ) * h := sub_add_cancel _ _
  let ω_minus : Ω := θ (-δ) ω
  have hθ_δ : θ δ ω_minus = ω := by
    dsimp only [ω_minus]; rw [← θ.map_add, add_neg_cancel, θ.map_zero_apply]
  let u_hat : ℝ → E := ODE.glueForward δ 0 u
  have hu_pair := (mem_admissibleControls_of_pos hr).mp hu
  obtain ⟨hu_hat_m, hu_hat_norm⟩ :=
    aestronglyMeasurable_and_eLpNorm_glueForward hδ hT aestronglyMeasurable_zero hu_pair.1
  rw [hsum, eLpNorm_zero, max_eq_right (zero_le : (0 : ℝ≥0∞) ≤ _)] at hu_hat_norm
  rw [hsum] at hu_hat_m
  have hu_hat : u_hat ∈ admissibleControls r ((N : ℝ) * h) :=
    (mem_admissibleControls_of_pos hr).mpr ⟨hu_hat_m, hu_hat_norm.trans_lt hu_pair.2⟩
  let γ₁ : ℝ → E := fun τ ↦ naFlow θ f hcont hL τ ω_minus (a ω_minus)
  let γ₂ : ℝ → E := naControlledTrajectory θ f hcont hL hT
    (integrableOn_of_mem_admissibleControls hu) ω (a ω)
  have hγ₁ : IsNAControlledTrajectoryOn θ f 0 ω_minus (a ω_minus) δ γ₁ :=
    isNAControlledTrajectoryOn_zero_naFlow θ f hcont hL hδ ω_minus (a ω_minus)
  have hγ₂ : IsNAControlledTrajectoryOn θ f u (θ δ ω_minus) (γ₁ δ) T γ₂ := by
    rw [hθ_δ, show γ₁ δ = a ω by dsimp [γ₁]; rw [← ha.apply_flow_eq hδ ω_minus, hθ_δ]]
    exact isNAControlledTrajectoryOn_naControlledTrajectory θ f hcont hL hT
      (integrableOn_of_mem_admissibleControls hu) ω (a ω)
  have hglued := hγ₁.glue hcont integrableOn_zero (integrableOn_of_mem_admissibleControls hu) hγ₂
  rw [hsum] at hglued
  refine ⟨N, ω_minus, u_hat, hu_hat, by rw [← hsum, add_comm δ T, θ.map_add, hθ_δ], ?_,
    hu_hat_norm⟩
  rw [← eq_naControlledTrajectory θ f hcont hL (mul_nonneg N.cast_nonneg hh.le)
      (integrableOn_of_mem_admissibleControls hu_hat) hglued ⟨mul_nonneg N.cast_nonneg hh.le,
        le_rfl⟩,
    ← hsum, ODE.glueForward_eq_right hγ₂.apply_zero (le_add_of_nonneg_right hT),
    add_sub_cancel_left]

private lemma grid_naControlledTrajectory_mem_naDiscreteExactReachable {h r : ℝ} (hh : 0 < h)
    (hr : 0 < r) {S : Set (Ω × E)} :
    ∀ (N : ℕ) {ω₀ : Ω} {x₀ : E} {u : ℝ → E} {γ : ℝ → E}, (ω₀, x₀) ∈ S →
      u ∈ admissibleControls r (N * h) → IsNAControlledTrajectoryOn θ f u ω₀ x₀ (N * h) γ →
      (θ (N * h) ω₀, γ (N * h)) ∈ naDiscreteExactReachable θ f hcont hL (alphaStep L h r) h S N
  | 0, ω₀, x₀, _, γ, hp, _, hγ => by
    rw [Nat.cast_zero, zero_mul] at hγ ⊢; rw [θ.map_zero_apply, hγ.apply_zero]; exact hp
  | N + 1, ω₀, x₀, u, γ, hp, hu, hγ => by
    let t₁ : ℝ := (N : ℝ) * h
    have ht₁ : 0 ≤ t₁ := mul_nonneg N.cast_nonneg hh.le
    have hsum : t₁ + h = ((N + 1 : ℕ) : ℝ) * h := by dsimp [t₁]; push_cast; ring
    have hu_pair := (mem_admissibleControls_of_pos hr).mp hu
    have hμ_le : volume.restrict (Icc 0 t₁) ≤ volume.restrict (Icc 0 (((N + 1 : ℕ) : ℝ) * h)) :=
      Measure.restrict_mono (Icc_subset_Icc_right (hsum ▸ le_add_of_nonneg_right hh.le)) le_rfl
    have hih := grid_naControlledTrajectory_mem_naDiscreteExactReachable hh hr N hp
      ((mem_admissibleControls_of_pos hr).mpr
        ⟨hu_pair.1.mono_measure hμ_le, (eLpNorm_mono_measure u hμ_le).trans_lt hu_pair.2⟩)
      (hγ.restrict ht₁ (hsum ▸ le_add_of_nonneg_right hh.le))
    let u_s : ℝ → E := u ∘ fun τ ↦ τ + t₁; let γ_s : ℝ → E := fun τ ↦ γ (τ + t₁)
    have hmp : MeasurePreserving (fun τ ↦ τ + t₁)
        (volume.restrict (Icc 0 h)) (volume.restrict (Icc t₁ (t₁ + h))) := by
      simpa only [zero_add, add_comm h t₁] using measurePreserving_add_const_Icc t₁ 0 h
    have hμ_st : volume.restrict (Icc t₁ (t₁ + h)) ≤
        volume.restrict (Icc 0 (((N + 1 : ℕ) : ℝ) * h)) :=
      Measure.restrict_mono (hsum ▸ Icc_subset_Icc ht₁ le_rfl) le_rfl
    have hu_sm := hu_pair.1.mono_measure hμ_st
    have hu_s : u_s ∈ admissibleControls r h := (mem_admissibleControls_of_pos hr).mpr
      ⟨hu_sm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving,
        (eLpNorm_comp_measurePreserving hu_sm hmp).trans_lt
          ((eLpNorm_mono_measure u hμ_st).trans_lt hu_pair.2)⟩
    have hγ_s : IsNAControlledTrajectoryOn θ f u_s (θ t₁ ω₀) (γ t₁) h γ_s := by
      have hmaps : MapsTo (fun τ : ℝ ↦ τ + t₁) (Icc 0 h) (Icc 0 (((N + 1 : ℕ) : ℝ) * h)) :=
        fun _ hτ ↦ ⟨add_nonneg hτ.1 ht₁, by dsimp only; linarith [hτ.2, hsum]⟩
      have hg_all : IntegrableOn (fun τ ↦ f (θ τ ω₀) (γ τ) + u τ)
          (Icc 0 (((N + 1 : ℕ) : ℝ) * h)) :=
        (hcont.comp_continuousOn ((θ.continuous continuous_id continuous_const).continuousOn
          |>.prodMk hγ.continuousOn)).integrableOn_Icc.add
          (integrableOn_of_mem_admissibleControls hu)
      have hadd_c : Continuous (fun τ : ℝ ↦ τ + t₁) := by fun_prop
      refine ⟨hh.le, hγ.continuousOn.comp hadd_c.continuousOn hmaps, fun s hs ↦ ?_⟩
      have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁).mpr
        (hg_all.mono_set (Icc_subset_Icc_right (hsum ▸ le_add_of_nonneg_right hh.le)))
      have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_left hs.1)).mpr
        (hg_all.mono_set fun _ hτ ↦ ⟨ht₁.trans hτ.1, by linarith [hτ.2, hs.2, hsum]⟩)
      dsimp only [γ_s, u_s, comp_apply]
      rw [hγ.eq_add_intervalIntegral (hmaps hs),
        ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, ← add_assoc,
        ← hγ.eq_add_intervalIntegral ⟨ht₁, hsum ▸ le_add_of_nonneg_right hh.le⟩]
      congr 1
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun τ ↦ f (θ τ ω₀) (γ τ) + u τ) t₁ (a := 0) (b := s)
      rw [zero_add] at hcomp; rw [← hcomp]
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [θ.map_add]
    rw [naDiscreteExactReachable_succ_of_pos θ f hcont hL (alphaStep_pos L.coe_nonneg hh hr)]
    refine ⟨(θ t₁ ω₀, γ t₁), hih, by rw [← θ.map_add, add_comm h t₁, hsum], ?_⟩
    have heq := eq_naControlledTrajectory θ f hcont hL hh.le
      (integrableOn_of_mem_admissibleControls hu_s) hγ_s ⟨hh.le, le_rfl⟩
    simpa only [γ_s, add_comm h t₁, hsum, ← heq] using
      norm_naControlledTrajectory_sub_naFlow_lt θ f hcont hL hh hr hu_s (θ t₁ ω₀) (γ t₁)

/-- **Continuous-to-discrete reachability inclusion**: for an invariant graph `a`, `r > 0`, and
`h > 0`, every state in `naReachableSet θ f r (invariantGraphSet a)` lies in
`naDiscreteReachableSet θ f hcont hL (alphaStep L h r) h (invariantGraphSet a)`. -/
theorem naReachableSet_subset_naDiscreteReachableSet {a : Ω → E}
    (ha : IsInvariantGraph θ f hcont hL a) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    naReachableSet θ f r (invariantGraphSet a) ⊆
      naDiscreteReachableSet θ f hcont hL (alphaStep L h r) h (invariantGraphSet a) := by
  rw [naReachableSet_invariantGraphSet θ f hcont hL r a]
  rintro _ ⟨ω, T, hT, u, hu, rfl⟩
  obtain ⟨N, ω_minus, u_hat, hu_hat, hθ, hγ_eq, -⟩ :=
    exists_aligned_naControlledTrajectory ha hh hT hr ω hu
  rw [← hθ, ← hγ_eq, mem_naDiscreteReachableSet_iff]
  exact ⟨N, grid_naControlledTrajectory_mem_naDiscreteExactReachable hh hr N
    (mem_invariantGraphSet_iff.mpr rfl) hu_hat
    (isNAControlledTrajectoryOn_naControlledTrajectory θ f hcont hL
      (mul_nonneg N.cast_nonneg hh.le) (integrableOn_of_mem_admissibleControls hu_hat)
      ω_minus (a ω_minus))⟩

/-- **Sampling bounds for nonautonomous intensity**: for any invariant graph `a` with finite
continuous intensity and `h > 0`, the sampled intensity is finite and satisfies
$\frac{h \mu_{\mathrm{na}}(\mathcal{A})}{1 + L h} \le \mu_{\mathrm{na}, h}(\mathcal{A}) \le
\alpha_h(\mu_{\mathrm{na}}(\mathcal{A}))$. -/
theorem naSampledIntensity_bounds {a : Ω → E} (ha : IsInvariantGraph θ f hcont hL a)
    (hfin : naIntensityENNReal θ f hcont hL a < ⊤) {h : ℝ} (hh : 0 < h) :
    naSampledIntensityENNReal θ f hcont hL h a < ⊤ ∧
      (h * naIntensity θ f hcont hL a) / (1 + (L : ℝ) * h) ≤
        naSampledIntensity θ f hcont hL h a ∧
      naSampledIntensity θ f hcont hL h a ≤ alphaStep L h (naIntensity θ f hcont hL a) := by
  set μ := naIntensity θ f hcont hL a
  have hμ_nn : 0 ≤ μ := naIntensity_nonneg θ f hcont hL a
  have hub_enn : naSampledIntensityENNReal θ f hcont hL h a ≤
      ENNReal.ofReal (alphaStep L h μ) := by
    refine sSup_le ?_; rintro _ ⟨ε, hε, rfl, K, hK, hsub⟩
    rcases hε.eq_or_lt with rfl | hε_pos
    · simp
    · let r : ℝ := ε / alphaStep L h 1
      have hr_pos : 0 < r := div_pos hε_pos (alphaStep_pos L.coe_nonneg hh zero_lt_one)
      have hα_r : alphaStep L h r = ε := alphaStep_div_one L.coe_nonneg hh ε
      have hinc := naReachableSet_subset_naDiscreteReachableSet ha hr_pos hh; rw [hα_r] at hinc
      have hr_le : r ≤ μ := le_naIntensity_of_admissible hr_pos.le hfin.ne
        ⟨K, hK, (closure_mono hinc).trans hsub⟩
      exact ENNReal.ofReal_le_ofReal (hα_r ▸ alphaStep_mono L.coe_nonneg hh.le hr_le)
  have hsamp_lt : naSampledIntensityENNReal θ f hcont hL h a < ⊤ :=
    hub_enn.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hsamp_lt, ?_, (ENNReal.toReal_mono ENNReal.ofReal_ne_top hub_enn).trans_eq
    (ENNReal.toReal_ofReal (alphaStep_nonneg L.coe_nonneg hh.le hμ_nn))⟩
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · rw [← hμ0, mul_zero, zero_div]; exact naSampledIntensity_nonneg θ f hcont hL h a
  · have h1Lh : 0 < 1 + (L : ℝ) * h := by positivity
    refine le_of_forall_lt_imp_le_of_dense fun ε hεB ↦ ?_
    rcases le_or_gt ε 0 with hε0 | hε_pos
    · exact hε0.trans (naSampledIntensity_nonneg θ f hcont hL h a)
    · have hbeta_lt : betaStep L h ε < μ := by
        rw [show betaStep L h ε = ((1 + (L : ℝ) * h) / h) * ε by
          rw [betaStep_def]; field_simp [hh.ne']]
        exact (mul_lt_mul_of_pos_left hεB (div_pos h1Lh hh)).trans_eq
          (by field_simp [hh.ne', h1Lh.ne'])
      obtain ⟨K, hK, hsub⟩ :=
        admissible_of_lt_naIntensity (betaStep_nonneg L.coe_nonneg hh hε_pos.le) hbeta_lt
      exact (ENNReal.ofReal_le_iff_le_toReal hsamp_lt.ne).mp
        (ofReal_le_naSampledIntensityENNReal hε_pos.le ⟨K, hK, (closure_mono
          (naDiscreteReachableSet_subset_naReachableSet θ f hcont hL hh hε_pos _)).trans hsub⟩)

/-- **Normalized nonautonomous sampling bounds** for `0 < L` and `0 < h`:
$\frac{\mu_{\mathrm{na}}(\mathcal{A})}{1 + L h} \le \frac{\mu_{\mathrm{na}, h}(\mathcal{A})}{h}
\le \mu_{\mathrm{na}}(\mathcal{A}) \frac{e^{L h} - 1}{L h}$. -/
theorem div_naSampledIntensity_bounds_of_pos (hL_pos : 0 < (L : ℝ)) {a : Ω → E}
    (ha : IsInvariantGraph θ f hcont hL a) (hfin : naIntensityENNReal θ f hcont hL a < ⊤)
    {h : ℝ} (hh : 0 < h) :
    naIntensity θ f hcont hL a / (1 + (L : ℝ) * h) ≤
        naSampledIntensity θ f hcont hL h a / h ∧
      naSampledIntensity θ f hcont hL h a / h ≤
        naIntensity θ f hcont hL a * ((Real.exp ((L : ℝ) * h) - 1) / ((L : ℝ) * h)) := by
  obtain ⟨-, hlo, hhi⟩ := naSampledIntensity_bounds ha hfin hh
  have h1Lh : (0 : ℝ) < 1 + (L : ℝ) * h := by positivity
  refine ⟨?_, ?_⟩
  · simpa [show (h * naIntensity θ f hcont hL a / (1 + (L : ℝ) * h)) / h =
      naIntensity θ f hcont hL a / (1 + (L : ℝ) * h) by field_simp [hh.ne', h1Lh.ne']] using
      div_le_div_of_nonneg_right hlo hh.le
  · rw [alphaStep_of_ne_zero hL_pos.ne'] at hhi
    simpa [show (naIntensity θ f hcont hL a * (Real.exp ((L : ℝ) * h) - 1) / (L : ℝ)) / h =
      naIntensity θ f hcont hL a * ((Real.exp ((L : ℝ) * h) - 1) / ((L : ℝ) * h)) by
        field_simp [hh.ne', hL_pos.ne']] using div_le_div_of_nonneg_right hhi hh.le

/-- **Convergence of normalized sampled nonautonomous intensity**:
$\lim_{h \downarrow 0} \mu_{\mathrm{na}, h}(\mathcal{A}) / h = \mu_{\mathrm{na}}(\mathcal{A})$. -/
theorem tendsto_naSampledIntensity_div {a : Ω → E} (ha : IsInvariantGraph θ f hcont hL a)
    (hfin : naIntensityENNReal θ f hcont hL a < ⊤) :
    Tendsto (fun h ↦ naSampledIntensity θ f hcont hL h a / h)
      (𝓝[>] 0) (𝓝 (naIntensity θ f hcont hL a)) := by
  set μ := naIntensity θ f hcont hL a
  have hlo_t : Tendsto (fun h : ℝ ↦ μ / (1 + (L : ℝ) * h)) (𝓝[>] 0) (𝓝 μ) := by
    have hc : ContinuousAt (fun h : ℝ ↦ μ / (1 + (L : ℝ) * h)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by simp)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hhi_t : Tendsto (fun h : ℝ ↦ alphaStep L h μ / h) (𝓝[>] 0) (𝓝 μ) := by
    by_cases hL0 : L = 0
    · subst hL0; refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); simp [hh.ne']
    · have hL_ne : (L : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hL0
      have hd : HasDerivAt (fun h : ℝ ↦ Real.exp ((L : ℝ) * h)) (L : ℝ) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (L : ℝ)).exp
      have hmul := ((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦
          mem_compl_singleton_iff.mpr hx.out.ne')).const_mul (μ / (L : ℝ))
      rw [div_mul_cancel₀ μ hL_ne] at hmul; refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp only [alphaStep_of_ne_zero hL_ne, zero_add, mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp [hh.ne', hL_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have h1Lh : (0 : ℝ) < 1 + (L : ℝ) * h := by positivity
    have hlo := (naSampledIntensity_bounds ha hfin hh).2.1; change h * μ / _ ≤ _ at hlo
    simpa [show (h * μ / (1 + (L : ℝ) * h)) / h = μ / (1 + (L : ℝ) * h) by
      field_simp [hh.ne', h1Lh.ne']] using div_le_div_of_nonneg_right hlo hh.le
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact div_le_div_of_nonneg_right (naSampledIntensity_bounds ha hfin hh).2.2 hh.le

private lemma exp_sub_one_sub_le_sq_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x := by
  have hint_exp (s : ℝ) : (∫ u in 0..s, Real.exp u) = Real.exp s - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ Real.hasDerivAt_exp u)
      (Real.continuous_exp.intervalIntegrable 0 s), Real.exp_zero]
  have h1 : ∀ s ∈ Icc 0 x, Real.exp s - 1 ≤ x * Real.exp x := fun s hs ↦ by
    rw [← hint_exp s]
    refine (intervalIntegral.integral_mono_on hs.1 (Real.continuous_exp.intervalIntegrable 0 s)
      intervalIntegrable_const fun u hu ↦ Real.exp_le_exp.mpr (hu.2.trans hs.2)).trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs.2 (Real.exp_nonneg x)
  have hint2 : (∫ s in 0..x, (Real.exp s - 1)) = Real.exp x - 1 - x := by
    rw [intervalIntegral.integral_sub (Real.continuous_exp.intervalIntegrable 0 x)
      intervalIntegrable_const, hint_exp, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
  rw [← hint2]
  refine (intervalIntegral.integral_mono_on hx
    ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 x) intervalIntegrable_const
    h1).trans ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring_nf; exact le_rfl

/-- **First-order $O(h)$ sampling rate**: as $h \downarrow 0$,
$\mu_{\mathrm{na}, h}(\mathcal{A}) / h - \mu_{\mathrm{na}}(\mathcal{A}) = O(h)$. -/
theorem isBigO_naSampledIntensity_div_sub {a : Ω → E} (ha : IsInvariantGraph θ f hcont hL a)
    (hfin : naIntensityENNReal θ f hcont hL a < ⊤) :
    IsBigO (𝓝[>] 0)
      (fun h ↦ naSampledIntensity θ f hcont hL h a / h - naIntensity θ f hcont hL a) id := by
  set μ := naIntensity θ f hcont hL a
  have hμ_nn : 0 ≤ μ := naIntensity_nonneg θ f hcont hL a
  refine IsBigO.of_bound (μ * (L : ℝ) * Real.exp (L : ℝ)) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h ⟨hh, hh1⟩
  obtain ⟨-, hlo, hhi⟩ := naSampledIntensity_bounds ha hfin hh
  change h * μ / _ ≤ _ at hlo; change _ ≤ alphaStep L h μ at hhi
  have h1Lh : (0 : ℝ) < 1 + (L : ℝ) * h := by positivity
  have hlo' : -(μ * (L : ℝ) * Real.exp (L : ℝ) * h) ≤
      naSampledIntensity θ f hcont hL h a / h - μ := by
    have hd := div_le_div_of_nonneg_right hlo hh.le
    rw [show (h * μ / (1 + (L : ℝ) * h)) / h = μ / (1 + (L : ℝ) * h) by
      field_simp [hh.ne', h1Lh.ne']] at hd
    have hsub : μ / (1 + (L : ℝ) * h) - μ = -(μ * (L : ℝ) * h / (1 + (L : ℝ) * h)) := by
      field_simp [h1Lh.ne']; ring
    have h1exp : (1 : ℝ) ≤ Real.exp (L : ℝ) := Real.one_le_exp L.coe_nonneg
    have hle1 : (μ * (L : ℝ) * h) / (1 + (L : ℝ) * h) ≤
        μ * (L : ℝ) * Real.exp (L : ℝ) * h := by
      calc (μ * (L : ℝ) * h) / (1 + (L : ℝ) * h)
        _ ≤ (μ * (L : ℝ) * h) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one
            (by linarith [mul_nonneg L.coe_nonneg hh.le])
        _ = μ * (L : ℝ) * 1 * h := by ring
        _ ≤ μ * (L : ℝ) * Real.exp (L : ℝ) * h :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1exp (by positivity)) hh.le
    linarith
  have hhi' : naSampledIntensity θ f hcont hL h a / h - μ ≤
      μ * (L : ℝ) * Real.exp (L : ℝ) * h := by
    have hd := div_le_div_of_nonneg_right hhi hh.le
    by_cases hL0 : L = 0
    · subst hL0; simp [hh.ne'] at hd ⊢; linarith
    · have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)
      rw [alphaStep_of_ne_zero hL_pos.ne'] at hd
      have hexp := exp_sub_one_sub_le_sq_mul_exp (mul_nonneg L.coe_nonneg hh.le)
      have hquot : (Real.exp ((L : ℝ) * h) - 1) / ((L : ℝ) * h) - 1 ≤
          (L : ℝ) * Real.exp (L : ℝ) * h := by
        rw [show (Real.exp ((L : ℝ) * h) - 1) / ((L : ℝ) * h) - 1 =
          (Real.exp ((L : ℝ) * h) - 1 - (L : ℝ) * h) / ((L : ℝ) * h) by
            field_simp [hL_pos.ne', hh.ne']]
        calc (Real.exp ((L : ℝ) * h) - 1 - (L : ℝ) * h) / ((L : ℝ) * h)
          _ ≤ (((L : ℝ) * h) ^ 2 * Real.exp ((L : ℝ) * h)) / ((L : ℝ) * h) :=
              div_le_div_of_nonneg_right hexp (by positivity)
          _ = (L : ℝ) * Real.exp ((L : ℝ) * h) * h := by field_simp [hL_pos.ne', hh.ne']
          _ ≤ (L : ℝ) * Real.exp (L : ℝ) * h := by
              gcongr; exact mul_le_of_le_one_right L.coe_nonneg hh1
      have htop : (μ * (Real.exp ((L : ℝ) * h) - 1) / (L : ℝ)) / h - μ =
          μ * ((Real.exp ((L : ℝ) * h) - 1) / ((L : ℝ) * h) - 1) := by
        field_simp [hL_pos.ne', hh.ne']
      exact (sub_le_sub_right hd μ).trans (htop.trans_le
        ((mul_le_mul_of_nonneg_left hquot hμ_nn).trans_eq (by ring)))
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hh.le, abs_le]; exact ⟨hlo', hhi'⟩
end MutualInclusionsAndSampling

end Papers.arxiv_2608_02933
