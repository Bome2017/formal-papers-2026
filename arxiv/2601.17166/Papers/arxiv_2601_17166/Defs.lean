module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amandip Sangha, "Recovering Riemannian
   Geometry from Diffusion", arXiv:2601.17166, https://arxiv.org/abs/2601.17166. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Standing Definitions for Intrinsic Geometric Reconstruction from Diffusion

This module formalizes the metric-free diffusion definitions and standing assumptions of Section 2.1
and Section 3.1 of Amandip Sangha, *Recovering Riemannian Geometry from Diffusion*
(`arXiv:2601.17166`):

* `IsSmoothPositiveMeasure`: Assumption 2.1 `(D5)` stating that the reference Borel measure `μ` on a
  smooth manifold `M` has a smooth strictly positive coordinate density in every chart (formulated
  without assuming any Riemannian metric), together with its local finiteness, `σ`-finiteness, and
  full-support (`Measure.IsOpenPosMeasure`) consequences.
* `inL2GeneratorDomain`, `l2Generator`, `hasDirichletLimit`, `inDirichletDomain`, `dirichletForm`:
  the `L^2(M, μ)` generator `L` and symmetric Dirichlet form `E` associated with a strongly
  continuous semigroup `(P_t)_{t ≥ 0}`, with `E(f, g) = -⟪L f, g⟫_{L^2(μ)}` on `Dom(L)` and
  symmetry of `L` for symmetric semigroups.
* `DiffusionSemigroup`: conservative symmetric strongly local regular Markov `C_0`-semigroup
  satisfying Assumption 2.1 and possessing a dense invariant smooth algebraic core
  `core ⊆ C^∞(M)` containing `C_c^∞(M)` (Remark 2.3).
* `semigroupCarreDuChampTendsto` and `FirstOrderDiffusionCalculus`: the intrinsic semigroup limit
  `\eqref{eq:Gamma-semigroup}` for the carré du champ `Γ` and Assumption 2.2 (smoothness, symmetry,
  bilinearity, first-jet dependence, locality, Leibniz rule, and one-variable chain rule), together
  with derived algebraic rules.
* `carreDuChampSq`, `iteratedCarreDuChamp`, `polarizedIteratedCarreDuChamp`,
  `intrinsicDiffusionEdist`: the quadratic carré du champ `Γ(f)`, Bakry–Émery iterated carré du
  champ `Γ_2(f)` and its polarization `Γ_2(f, g)` (Section 4.2), and the dual variational intrinsic
  diffusion distance `d_Γ(x, y)` (`\eqref{eq:dual-dGamma}`, Section 3.1).
* `exists_contMDiff_hasCompactSupport_eq_one_nhds` and
  `exists_contMDiff_hasCompactSupport_mvfderiv_eq`: smooth compactly supported cutoff and first-jet
  realization helpers on `M`.

## Main declarations

* `Papers.arxiv_2601_17166.IsSmoothPositiveMeasure`
* `Papers.arxiv_2601_17166.inL2GeneratorDomain`, `Papers.arxiv_2601_17166.l2Generator`
* `Papers.arxiv_2601_17166.inDirichletDomain`, `Papers.arxiv_2601_17166.dirichletForm`
* `Papers.arxiv_2601_17166.DiffusionSemigroup`
* `Papers.arxiv_2601_17166.FirstOrderDiffusionCalculus`
* `Papers.arxiv_2601_17166.iteratedCarreDuChamp`,
  `Papers.arxiv_2601_17166.polarizedIteratedCarreDuChamp`
* `Papers.arxiv_2601_17166.intrinsicDiffusionEdist`

## Source correspondence

* `main.tex` (`arXiv:2601.17166v1`):
  * Lines 178–191: `inL2GeneratorDomain`, `l2Generator`, `hasDirichletLimit`, `inDirichletDomain`,
    `dirichletForm`, `dirichletForm_eq_neg_inner_l2Generator`.
  * Assumption 2.1 (`\label{ass:D}`, lines 193–205) & Remark 2.3 (lines 247–254):
    `IsSmoothPositiveMeasure`, `DiffusionSemigroup`.
  * Equation `\eqref{eq:Gamma-semigroup}` (lines 210–219) & Assumption 2.2 (lines 224–246):
    `semigroupCarreDuChampTendsto`, `FirstOrderDiffusionCalculus`, `carreDuChampSq`.
  * Equation `\eqref{eq:dual-dGamma}` (lines 596–603): `intrinsicDiffusionEdist`.
  * Remark 4.2 (lines 799–814) & lines 1068–1074: `iteratedCarreDuChamp`,
    `polarizedIteratedCarreDuChamp`.
-/

public section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2601_17166

/-! ### 1. Metric-free smooth positive reference measures (Assumption 2.1 (D5)) -/

section SmoothPositiveMeasure

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]

/-- Assumption 2.1 `(D5)`: `μ` is a smooth positive Borel measure on `M`, meaning that on the source
of every preferred coordinate chart `chartAt H α` there is a smooth (`C^∞`) strictly positive
coordinate density `w` with respect to coordinate Lebesgue measure `(Module.finBasis ℝ E).addHaar`.
This formulation requires no Riemannian metric on `M`. -/
def IsSmoothPositiveMeasure (μ : Measure M) : Prop :=
  ∀ α : M, ∃ w : M → ℝ,
    ContMDiffOn I 𝓘(ℝ) ∞ w (chartAt H α).source ∧
    (∀ x ∈ (chartAt H α).source, 0 < w x) ∧
    ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt H α).source →
      μ s = ∫⁻ y in extChartAt I α '' s,
        ENNReal.ofReal (w ((extChartAt I α).symm y)) ∂(Module.finBasis ℝ E).addHaar

/-- Unfolding lemma for `IsSmoothPositiveMeasure`. -/
theorem isSmoothPositiveMeasure_def (μ : Measure M) :
    IsSmoothPositiveMeasure I μ ↔
      ∀ α : M, ∃ w : M → ℝ,
        ContMDiffOn I 𝓘(ℝ) ∞ w (chartAt H α).source ∧
        (∀ x ∈ (chartAt H α).source, 0 < w x) ∧
        ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt H α).source →
          μ s = ∫⁻ y in extChartAt I α '' s,
            ENNReal.ofReal (w ((extChartAt I α).symm y)) ∂(Module.finBasis ℝ E).addHaar := by
  rfl

variable {I}

/-- Every smooth positive measure on a boundaryless manifold is locally finite. -/
theorem IsSmoothPositiveMeasure.isLocallyFiniteMeasure
    [I.Boundaryless] [BorelSpace M] {μ : Measure M}
    (hμ : IsSmoothPositiveMeasure I μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨w, hw_smooth, _, hw_eq⟩ := hμ x
  have htarget : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    extChartAt_target_mem_nhds (I := I) x
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp htarget
  set r' := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hcball : closedBall (extChartAt I x x) r' ⊆ (extChartAt I x).target :=
    (closedBall_subset_ball (half_lt_self hr_pos)).trans hball
  set U := (extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) r'
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' x isOpen_ball
  have hxU : x ∈ U := ⟨mem_extChartAt_source x, mem_ball_self hr'_pos⟩
  refine ⟨U, hU_open.mem_nhds hxU, ?_⟩
  have hU_sub : U ⊆ (chartAt H x).source := by
    rw [← extChartAt_source (I := I)]
    exact inter_subset_left
  rw [hw_eq hU_open.measurableSet hU_sub]
  have himg : extChartAt I x '' U ⊆ closedBall (extChartAt I x x) r' := by
    rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
    exact ball_subset_closedBall hy
  have hK : IsCompact (closedBall (extChartAt I x x) r') :=
    isCompact_closedBall (extChartAt I x x) r'
  have hw_cont : ContinuousOn (fun y ↦ w ((extChartAt I x).symm y))
      (closedBall (extChartAt I x x) r') := by
    refine hw_smooth.continuousOn.comp ((continuousOn_extChartAt_symm x).mono hcball) ?_
    intro y hy
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x).map_target (hcball hy)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw_cont
  calc ∫⁻ y in extChartAt I x '' U,
        ENNReal.ofReal (w ((extChartAt I x).symm y)) ∂(Module.finBasis ℝ E).addHaar
      ≤ ∫⁻ y in closedBall (extChartAt I x x) r',
          ENNReal.ofReal (w ((extChartAt I x).symm y)) ∂(Module.finBasis ℝ E).addHaar :=
        lintegral_mono_set himg
    _ ≤ ∫⁻ y in closedBall (extChartAt I x x) r',
          ENNReal.ofReal C ∂(Module.finBasis ℝ E).addHaar :=
        setLIntegral_mono' measurableSet_closedBall fun y hy ↦
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC y hy))
    _ = ENNReal.ofReal C * (Module.finBasis ℝ E).addHaar (closedBall (extChartAt I x x) r') := by
        rw [setLIntegral_const]
    _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- On a `σ`-compact boundaryless manifold, every smooth positive measure is `σ`-finite. -/
theorem IsSmoothPositiveMeasure.sigmaFinite
    [I.Boundaryless] [SigmaCompactSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsSmoothPositiveMeasure I μ) : SigmaFinite μ := by
  let _ : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  infer_instance

/-- Every smooth positive measure on a boundaryless manifold has full topological support
(`Measure.IsOpenPosMeasure`). -/
theorem IsSmoothPositiveMeasure.isOpenPosMeasure
    [I.Boundaryless] [BorelSpace M] {μ : Measure M}
    (hμ : IsSmoothPositiveMeasure I μ) : Measure.IsOpenPosMeasure μ := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨w, hw_smooth, hw_pos, hw_eq⟩ := hμ x
  set V := U ∩ (chartAt H x).source
  have hV_open : IsOpen V := hU.inter (chartAt H x).open_source
  have hxV : x ∈ V := ⟨hxU, mem_chart_source H x⟩
  have hw_cont : ContinuousAt (fun y ↦ w ((extChartAt I x).symm y)) (extChartAt I x x) := by
    have h1 : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
      continuousAt_extChartAt_symm x
    have hx_eq : (extChartAt I x).symm (extChartAt I x x) = x :=
      (extChartAt I x).left_inv (mem_extChartAt_source x)
    have h2 : ContinuousAt w x :=
      hw_smooth.continuousOn.continuousAt ((chartAt H x).open_source.mem_nhds hxV.2)
    exact ContinuousAt.comp (hx_eq.symm ▸ h2) h1
  have hwx_pos : 0 < w ((extChartAt I x).symm (extChartAt I x x)) := by
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact hw_pos x hxV.2
  set m := w x / 2
  have hm_pos : 0 < m := half_pos (hw_pos x hxV.2)
  have hev_w : ∀ᶠ y in 𝓝 (extChartAt I x x), m ≤ w ((extChartAt I x).symm y) := by
    refine hw_cont.eventually (Ici_mem_nhds ?_)
    dsimp only
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact half_lt_self (hw_pos x hxV.2)
  have hev_t : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    extChartAt_target_mem_nhds (I := I) x
  have hev_V : (extChartAt I x).symm ⁻¹' V ∈ 𝓝 (extChartAt I x x) := by
    refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact hV_open.mem_nhds hxV
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hev_t hev_V) hev_w)
  set S := (extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) r
  have hS_open : IsOpen S := isOpen_extChartAt_preimage' x isOpen_ball
  have hS_sub_V : S ⊆ V := by
    intro z ⟨hz_src, hz_ball⟩
    have hzv := (hball hz_ball).1.2
    simpa only [mem_preimage, (extChartAt I x).left_inv hz_src] using hzv
  have hS_sub_chart : S ⊆ (chartAt H x).source := hS_sub_V.trans inter_subset_right
  have himg_S : extChartAt I x '' S = ball (extChartAt I x x) r := by
    rw [PartialEquiv.image_source_inter_eq',
      PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.2 fun y hy ↦ (hball hy).1.1]
  have hpos_S : 0 < μ S := by
    rw [hw_eq hS_open.measurableSet hS_sub_chart, himg_S]
    calc 0 < ENNReal.ofReal m *
            (Module.finBasis ℝ E).addHaar (ball (extChartAt I x x) r) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm_pos).ne'
            (Metric.measure_ball_pos (Module.finBasis ℝ E).addHaar _ hr_pos).ne'
      _ = ∫⁻ _ in ball (extChartAt I x x) r, ENNReal.ofReal m ∂(Module.finBasis ℝ E).addHaar := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in ball (extChartAt I x x) r,
            ENNReal.ofReal (w ((extChartAt I x).symm y)) ∂(Module.finBasis ℝ E).addHaar :=
          setLIntegral_mono' measurableSet_ball fun y hy ↦
            ENNReal.ofReal_le_ofReal (hball hy).2
  exact (hpos_S.trans_le (measure_mono (hS_sub_V.trans inter_subset_left))).ne'

/-- Every continuous compactly supported real function on `M` belongs to `L^p(μ)` for every `p`
under a smooth positive measure `μ`. -/
theorem IsSmoothPositiveMeasure.memLp_of_continuous_hasCompactSupport
    [I.Boundaryless] [BorelSpace M] {μ : Measure M}
    (hμ : IsSmoothPositiveMeasure I μ) {f : M → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (p : ℝ≥0∞) :
    MemLp f p μ := by
  let _ : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  exact hf.memLp_of_hasCompactSupport hfc

end SmoothPositiveMeasure

/-! ### 2. `L^2(M, μ)` generator and symmetric Dirichlet form -/

section L2GeneratorAndDirichletForm

variable {M : Type*} [MeasurableSpace M] {μ : Measure M}

/-- Membership in the `L^2(μ)` domain `Dom(L)` of the infinitesimal generator of a semigroup
`(T_t)_{t ≥ 0}` on `Lp ℝ 2 μ`: the right-hand difference quotient `t⁻¹ • (T_t u - u)` converges in
`Lp ℝ 2 μ` as `t ↓ 0`. -/
def inL2GeneratorDomain (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u : Lp ℝ 2 μ) : Prop :=
  ∃ v : Lp ℝ 2 μ, Tendsto (fun t : ℝ ↦ t⁻¹ • (T t u - u)) (𝓝[>] 0) (𝓝 v)

/-- Unfolding lemma for `inL2GeneratorDomain`. -/
theorem inL2GeneratorDomain_def (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u : Lp ℝ 2 μ) :
    inL2GeneratorDomain T u ↔
      ∃ v : Lp ℝ 2 μ, Tendsto (fun t : ℝ ↦ t⁻¹ • (T t u - u)) (𝓝[>] 0) (𝓝 v) := by
  rfl

/-- The `L^2(μ)` infinitesimal generator `L u := lim_{t ↓ 0} t⁻¹ • (T_t u - u)` of a semigroup
`(T_t)_{t ≥ 0}` on `Lp ℝ 2 μ`. -/
def l2Generator (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ t⁻¹ • (T t u - u))

/-- Unfolding lemma for `l2Generator`. -/
theorem l2Generator_def (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u : Lp ℝ 2 μ) :
    l2Generator T u = limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ t⁻¹ • (T t u - u)) := by
  rfl

/-- For `u ∈ Dom(L)`, `t⁻¹ • (T_t u - u)` converges in `Lp ℝ 2 μ` to `l2Generator T u` as
`t ↓ 0`. -/
theorem tendsto_l2Generator {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {u : Lp ℝ 2 μ}
    (hu : inL2GeneratorDomain T u) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (T t u - u)) (𝓝[>] 0) (𝓝 (l2Generator T u)) := by
  obtain ⟨v, hv⟩ := hu
  have hlim : l2Generator T u = v := hv.limUnder_eq
  rwa [hlim]

/-- Identification of `l2Generator T u` from any `L^2(μ)` limit of `t⁻¹ • (T_t u - u)`. -/
theorem l2Generator_eq_of_tendsto {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {u v : Lp ℝ 2 μ}
    (hv : Tendsto (fun t : ℝ ↦ t⁻¹ • (T t u - u)) (𝓝[>] 0) (𝓝 v)) :
    l2Generator T u = v :=
  hv.limUnder_eq

/-- Existence of the finite limit defining the Dirichlet form
`E(u, v) = lim_{t ↓ 0} t⁻¹ ⟪u - T_t u, v⟫_{L^2(μ)}`. -/
def hasDirichletLimit (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u v : Lp ℝ 2 μ) : Prop :=
  ∃ c : ℝ, Tendsto (fun t : ℝ ↦ t⁻¹ * ⟪u - T t u, v⟫_ℝ) (𝓝[>] 0) (𝓝 c)

/-- Unfolding lemma for `hasDirichletLimit`. -/
theorem hasDirichletLimit_def (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u v : Lp ℝ 2 μ) :
    hasDirichletLimit T u v ↔
      ∃ c : ℝ, Tendsto (fun t : ℝ ↦ t⁻¹ * ⟪u - T t u, v⟫_ℝ) (𝓝[>] 0) (𝓝 c) := by
  rfl

/-- Membership in the Dirichlet form domain `D(E) = {u ∈ L^2(μ) : E(u, u) < ∞}` (existence of a
finite right-hand limit `lim_{t ↓ 0} t⁻¹ ⟪u - T_t u, u⟫_{L^2(μ)}`). -/
def inDirichletDomain (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u : Lp ℝ 2 μ) : Prop :=
  hasDirichletLimit T u u

/-- Unfolding lemma for `inDirichletDomain`. -/
@[simp]
theorem inDirichletDomain_iff (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u : Lp ℝ 2 μ) :
    inDirichletDomain T u ↔ hasDirichletLimit T u u := by
  rfl

/-- The Dirichlet form `E(u, v) := lim_{t ↓ 0} t⁻¹ ⟪u - T_t u, v⟫_{L^2(μ)}` associated with a
semigroup `(T_t)_{t ≥ 0}` on `Lp ℝ 2 μ`. -/
def dirichletForm (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u v : Lp ℝ 2 μ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ t⁻¹ * ⟪u - T t u, v⟫_ℝ)

/-- Unfolding lemma for `dirichletForm`. -/
theorem dirichletForm_def (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u v : Lp ℝ 2 μ) :
    dirichletForm T u v = limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ t⁻¹ * ⟪u - T t u, v⟫_ℝ) := by
  rfl

/-- Generator-form identity (`main.tex` line 190): for `u ∈ Dom(L)` and every `v ∈ L^2(μ)`, the
Dirichlet limit `hasDirichletLimit T u v` exists and equals `-⟪L u, v⟫_{L^2(μ)}`. -/
theorem dirichletForm_eq_neg_inner_l2Generator {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    {u : Lp ℝ 2 μ} (hu : inL2GeneratorDomain T u) (v : Lp ℝ 2 μ) :
    hasDirichletLimit T u v ∧ dirichletForm T u v = -⟪l2Generator T u, v⟫_ℝ := by
  have hinner : Tendsto (fun t : ℝ ↦ ⟪-(t⁻¹ • (T t u - u)), v⟫_ℝ) (𝓝[>] 0)
      (𝓝 ⟪-(l2Generator T u), v⟫_ℝ) :=
    ((tendsto_l2Generator hu).neg).inner tendsto_const_nhds
  have hfun : (fun t : ℝ ↦ ⟪-(t⁻¹ • (T t u - u)), v⟫_ℝ) =
      fun t : ℝ ↦ t⁻¹ * ⟪u - T t u, v⟫_ℝ := by
    ext t
    rw [← smul_neg, neg_sub, real_inner_smul_left]
  rw [hfun, inner_neg_left] at hinner
  exact ⟨⟨-⟪l2Generator T u, v⟫_ℝ, hinner⟩, hinner.limUnder_eq⟩

/-- Every `u ∈ Dom(L)` belongs to the Dirichlet domain `D(E)`. -/
theorem inL2GeneratorDomain.inDirichletDomain {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    {u : Lp ℝ 2 μ} (hu : inL2GeneratorDomain T u) : inDirichletDomain T u :=
  (dirichletForm_eq_neg_inner_l2Generator hu u).1

/-- Symmetry of the `L^2(μ)` generator for a symmetric semigroup: if `T_t` is symmetric on
`Lp ℝ 2 μ` for all `t ≥ 0`, then `⟪L u, v⟫ = ⟪u, L v⟫` for all `u, v ∈ Dom(L)`. -/
theorem inner_l2Generator_eq_right {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hsym : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ u v : Lp ℝ 2 μ, ⟪T t u, v⟫_ℝ = ⟪u, T t v⟫_ℝ)
    {u v : Lp ℝ 2 μ} (hu : inL2GeneratorDomain T u) (hv : inL2GeneratorDomain T v) :
    ⟪l2Generator T u, v⟫_ℝ = ⟪u, l2Generator T v⟫_ℝ := by
  have hL : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (T t u - u), v⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪l2Generator T u, v⟫_ℝ) :=
    (tendsto_l2Generator hu).inner tendsto_const_nhds
  have hR : Tendsto (fun t : ℝ ↦ ⟪u, t⁻¹ • (T t v - v)⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪u, l2Generator T v⟫_ℝ) :=
    tendsto_const_nhds.inner (tendsto_l2Generator hv)
  have hev : (fun t : ℝ ↦ ⟪t⁻¹ • (T t u - u), v⟫_ℝ) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ ⟪u, t⁻¹ • (T t v - v)⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      hsym ht.le u v]
  exact tendsto_nhds_unique (hL.congr' hev) hR

end L2GeneratorAndDirichletForm

/-! ### 3. Standing diffusion semigroup (Assumption 2.1) and smooth first-order calculus
(Assumption 2.2) -/

/-- Pointwise convergence of the infinitesimal decorrelation quotient `\eqref{eq:Gamma-semigroup}`
`(1 / (2 t)) (P_t(f g)(x) - P_t f(x) P_t g(x)) → h(x)` as `t ↓ 0`. -/
def semigroupCarreDuChampTendsto {M : Type*} (P : ℝ → (M → ℝ) → M → ℝ)
    (f g h : M → ℝ) : Prop :=
  ∀ x : M, Tendsto
    (fun t : ℝ ↦ (1 / (2 * t)) * (P t (f * g) x - P t f x * P t g x))
    (𝓝[>] 0) (𝓝 (h x))

/-- Unfolding lemma for `semigroupCarreDuChampTendsto`. -/
theorem semigroupCarreDuChampTendsto_def {M : Type*} (P : ℝ → (M → ℝ) → M → ℝ)
    (f g h : M → ℝ) :
    semigroupCarreDuChampTendsto P f g h ↔
      ∀ x : M, Tendsto
        (fun t : ℝ ↦ (1 / (2 * t)) * (P t (f * g) x - P t f x * P t g x))
        (𝓝[>] 0) (𝓝 (h x)) := by
  rfl

section DiffusionStructures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A conservative, symmetric, strongly local, regular Markov `C_0`-semigroup `(P_t)_{t ≥ 0}` on a
smooth manifold `M` with reference Borel measure `μ`, bundling Assumption 2.1 and
the smooth invariant core of Remark 2.3 without assuming any Riemannian metric on `M`. -/
structure DiffusionSemigroup (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] (μ : Measure M) where
  /-- The strongly continuous contraction semigroup `(P_t)_{t ≥ 0}` on `L^2(M, μ)`. -/
  l2Semigroup : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ
  /-- Pointwise action `(P_t f)(x)` on scalar functions `M → ℝ`. -/
  semigroup : ℝ → (M → ℝ) → M → ℝ
  /-- Local smooth differential generator `L : C^∞(M) → C^∞(M)` extending the `L^2(μ)` generator on
  the smooth core. -/
  generator : (M → ℝ) → M → ℝ
  /-- Smooth algebraic core `A ⊆ C^∞(M)` containing `C_c^∞(M)`, invariant under `(P_t)` and `L`
  (Remark 2.3). -/
  core : Set (M → ℝ)
  /-- Semigroup identity at `t = 0` on `L^2(M, μ)`. -/
  l2Semigroup_zero : l2Semigroup 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)
  /-- Semigroup composition law `P_{s+t} = P_s ∘ P_t` on `L^2(M, μ)` for `s, t ≥ 0`. -/
  l2Semigroup_add : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
    l2Semigroup (s + t) = (l2Semigroup s).comp (l2Semigroup t)
  /-- Strong right-continuity (`C_0`-semigroup property) on `L^2(M, μ)`. -/
  l2Semigroup_tendsto_zero : ∀ u : Lp ℝ 2 μ,
    Tendsto (fun t : ℝ ↦ l2Semigroup t u) (𝓝[≥] 0) (𝓝 u)
  /-- Pointwise identity at `t = 0`. -/
  semigroup_zero : ∀ f : M → ℝ, semigroup 0 f = f
  /-- Almost-everywhere compatibility between the `L^2(M, μ)` and pointwise semigroup actions. -/
  l2Semigroup_ae_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {f : M → ℝ} (hf : MemLp f 2 μ),
    (l2Semigroup t (hf.toLp f) : M → ℝ) =ᵐ[μ] semigroup t f
  /-- Assumption 2.1 `(D1)` (Markov property): `0 ≤ f ≤ 1 ⟹ 0 ≤ P_t f ≤ 1` for Borel `f`. -/
  markov : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {f : M → ℝ}, Measurable f →
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ x, 0 ≤ semigroup t f x ∧ semigroup t f x ≤ 1
  /-- Assumption 2.1 `(D1)` (conservativeness): `P_t 1 = 1` for `t ≥ 0`. -/
  conservative : ∀ ⦃t : ℝ⦄, 0 ≤ t → semigroup t (fun _ ↦ 1) = fun _ ↦ 1
  /-- Assumption 2.1 `(D2)` (`L^2(μ)` symmetry): `∫ (P_t u) v dμ = ∫ u (P_t v) dμ`. -/
  l2_symm : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ u v : Lp ℝ 2 μ,
    ⟪l2Semigroup t u, v⟫_ℝ = ⟪u, l2Semigroup t v⟫_ℝ
  /-- Assumption 2.1 `(D3)` (strong locality of `E`): `E(f, g) = 0` whenever `f` is constant on an
  open neighborhood of `tsupport g`. -/
  stronglyLocal : ∀ {f g : M → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
    inDirichletDomain l2Semigroup (hf.toLp f) →
    inDirichletDomain l2Semigroup (hg.toLp g) →
    (∃ c : ℝ, ∃ U : Set M, IsOpen U ∧ tsupport g ⊆ U ∧ ∀ x ∈ U, f x = c) →
    dirichletForm l2Semigroup (hf.toLp f) (hg.toLp g) = 0
  /-- Assumption 2.1 `(D4)` (uniform regularity in `C_c(M)`): every `f ∈ C_c(M)` is uniformly
  approximable by compactly supported functions in `core ⊆ D(E)`. -/
  dense_cc : ∀ {f : M → ℝ}, Continuous f → HasCompactSupport f → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ g ∈ core, Continuous g ∧ HasCompactSupport g ∧ ∀ x, |g x - f x| < ε
  /-- Every function in `core` belongs to `L^2(M, μ)`. -/
  core_memLp : ∀ {f : M → ℝ}, f ∈ core → MemLp f 2 μ
  /-- Assumption 2.1 `(D4)` / Remark 2.3: `core` is dense in `L^2(M, μ)`. -/
  core_dense_l2 : Dense (Set.range fun f : core ↦ (core_memLp f.2).toLp f.1)
  /-- Assumption 2.1 `(D5)`: `μ` is a smooth positive Borel measure on `M`. -/
  smoothMeasure : IsSmoothPositiveMeasure I μ
  /-- All compactly supported smooth functions `C_c^∞(M)` belong to `core`. -/
  cc_mem_core : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f → f ∈ core
  /-- Every element of `core` is smooth (`C^∞(M)`). -/
  core_smooth : ∀ {f : M → ℝ}, f ∈ core → ContMDiff I 𝓘(ℝ) ∞ f
  /-- Closure of `core` under addition. -/
  core_add : ∀ {f g : M → ℝ}, f ∈ core → g ∈ core → f + g ∈ core
  /-- Closure of `core` under real scalar multiplication. -/
  core_smul : ∀ (c : ℝ) {f : M → ℝ}, f ∈ core → c • f ∈ core
  /-- Closure of `core` under pointwise multiplication. -/
  core_mul : ∀ {f g : M → ℝ}, f ∈ core → g ∈ core → f * g ∈ core
  /-- Semigroup invariance of `core`: `f ∈ core ⟹ P_t f ∈ core` for `t ≥ 0`. -/
  core_semigroup : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {f : M → ℝ}, f ∈ core → semigroup t f ∈ core
  /-- Generator invariance of `core`: `f ∈ core ⟹ L f ∈ core`. -/
  core_generator : ∀ {f : M → ℝ}, f ∈ core → generator f ∈ core
  /-- Inclusion `core ⊆ Dom(L)` in `L^2(M, μ)`. -/
  core_inDomain : ∀ {f : M → ℝ} (hf : f ∈ core),
    inL2GeneratorDomain l2Semigroup ((core_memLp hf).toLp f)
  /-- Agreement of the `L^2(M, μ)` generator and the smooth generator `L` on `core`. -/
  core_l2Generator_ae : ∀ {f : M → ℝ} (hf : f ∈ core),
    (l2Generator l2Semigroup ((core_memLp hf).toLp f) : M → ℝ) =ᵐ[μ] generator f
  /-- Smoothness of `generator` on `C^∞(M)`. -/
  generator_smooth : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ (generator f)
  /-- Locality of `generator` on `C^∞(M)`: `L f (x)` depends only on the germ of `f` at `x`. -/
  generator_local : ∀ {f g : M → ℝ} {x : M},
    ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ g → f =ᶠ[𝓝 x] g →
    generator f x = generator g x

/-- Assumption 2.2 (*Smooth first-order diffusion calculus*): the carré du champ `Γ` extracted from
`(P_t)_{t ≥ 0}` via `\eqref{eq:Gamma-semigroup}` on the smooth core extends to a smooth symmetric
bilinear first-order derivation calculus on `C^∞(M)` satisfying first-jet dependence, locality, the
pointwise Leibniz rule, and the one-variable smooth chain rule. -/
structure FirstOrderDiffusionCalculus {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] {μ : Measure M}
    (P : DiffusionSemigroup I M μ) where
  /-- The carré du champ operator `Γ : C^∞(M) × C^∞(M) → C^∞(M)`. -/
  gamma : (M → ℝ) → (M → ℝ) → M → ℝ
  /-- Semigroup limit `\eqref{eq:Gamma-semigroup}` on the smooth core `P.core`. -/
  tendsto_core : ∀ {f g : M → ℝ}, f ∈ P.core → g ∈ P.core →
    semigroupCarreDuChampTendsto P.semigroup f g (gamma f g)
  /-- Smoothness: `f, g ∈ C^∞(M) ⟹ Γ(f, g) ∈ C^∞(M)`. -/
  gamma_smooth : ∀ {f g : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ g →
    ContMDiff I 𝓘(ℝ) ∞ (gamma f g)
  /-- Symmetry: `Γ(f, g) = Γ(g, f)` for `f, g ∈ C^∞(M)`. -/
  gamma_symm : ∀ {f g : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ g →
    gamma f g = gamma g f
  /-- Additivity in the first slot on `C^∞(M)`. -/
  gamma_add_left : ∀ {f₁ f₂ g : M → ℝ},
    ContMDiff I 𝓘(ℝ) ∞ f₁ → ContMDiff I 𝓘(ℝ) ∞ f₂ → ContMDiff I 𝓘(ℝ) ∞ g →
    gamma (f₁ + f₂) g = gamma f₁ g + gamma f₂ g
  /-- Real homogeneity in the first slot on `C^∞(M)`. -/
  gamma_smul_left : ∀ (c : ℝ) {f g : M → ℝ},
    ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ g →
    gamma (c • f) g = c • gamma f g
  /-- First-order jet dependence: `Γ(f, g)(x)` depends only on `df(x), dg(x)`. -/
  gamma_jet : ∀ {f₁ f₂ g₁ g₂ : M → ℝ} {x : M},
    ContMDiff I 𝓘(ℝ) ∞ f₁ → ContMDiff I 𝓘(ℝ) ∞ f₂ →
    ContMDiff I 𝓘(ℝ) ∞ g₁ → ContMDiff I 𝓘(ℝ) ∞ g₂ →
    mfderiv I 𝓘(ℝ) f₁ x = mfderiv I 𝓘(ℝ) f₂ x →
    mfderiv I 𝓘(ℝ) g₁ x = mfderiv I 𝓘(ℝ) g₂ x →
    gamma f₁ g₁ x = gamma f₂ g₂ x
  /-- Locality: if `g` is constant on an open neighborhood of `tsupport f`, then `Γ(f, g) = 0`. -/
  gamma_local : ∀ {f g : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ g →
    (∃ c : ℝ, ∃ U : Set M, IsOpen U ∧ tsupport f ⊆ U ∧ ∀ x ∈ U, g x = c) →
    gamma f g = 0
  /-- Pointwise Leibniz rule in the first slot: `Γ(f g, h) = f Γ(g, h) + g Γ(f, h)`. -/
  gamma_leibniz_left : ∀ {f g h : M → ℝ},
    ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ g → ContMDiff I 𝓘(ℝ) ∞ h →
    gamma (f * g) h = f * gamma g h + g * gamma f h
  /-- One-variable smooth chain rule: `Γ(φ ∘ f, g) = (φ' ∘ f) Γ(f, g)`. -/
  gamma_chain_left : ∀ {φ : ℝ → ℝ} {f g : M → ℝ},
    ContDiff ℝ ∞ φ → ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ g →
    gamma (φ ∘ f) g = (deriv φ ∘ f) * gamma f g

end DiffusionStructures

/-! ### 4. Derived algebraic rules for `FirstOrderDiffusionCalculus`, `Γ_2`, and `d_Γ` -/

section FirstOrderAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] {μ : Measure M}
  {P : DiffusionSemigroup I M μ} (C : FirstOrderDiffusionCalculus P)

/-- Additivity of `Γ` in the second slot on `C^∞(M)`. -/
theorem FirstOrderDiffusionCalculus.gamma_add_right {f g₁ g₂ : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg₁ : ContMDiff I 𝓘(ℝ) ∞ g₁) (hg₂ : ContMDiff I 𝓘(ℝ) ∞ g₂) :
    C.gamma f (g₁ + g₂) = C.gamma f g₁ + C.gamma f g₂ := by
  rw [C.gamma_symm hf (hg₁.add hg₂), C.gamma_add_left hg₁ hg₂ hf,
    C.gamma_symm hg₁ hf, C.gamma_symm hg₂ hf]

/-- Real scalar homogeneity of `Γ` in the second slot on `C^∞(M)`. -/
theorem FirstOrderDiffusionCalculus.gamma_smul_right (c : ℝ) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    C.gamma f (c • g) = c • C.gamma f g := by
  have hcg : ContMDiff I 𝓘(ℝ) ∞ (c • g) :=
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hg
  rw [C.gamma_symm hf hcg, C.gamma_smul_left c hg hf, C.gamma_symm hg hf]

/-- Pointwise Leibniz rule of `Γ` in the second slot: `Γ(h, f g) = f Γ(h, g) + g Γ(h, f)`. -/
theorem FirstOrderDiffusionCalculus.gamma_leibniz_right {f g h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    C.gamma h (f * g) = f * C.gamma h g + g * C.gamma h f := by
  rw [C.gamma_symm hh (hf.mul hg), C.gamma_leibniz_left hf hg hh,
    C.gamma_symm hg hh, C.gamma_symm hf hh]

/-- One-variable smooth chain rule of `Γ` in the second slot:
`Γ(f, φ ∘ g) = (φ' ∘ g) Γ(f, g)`. -/
theorem FirstOrderDiffusionCalculus.gamma_chain_right {φ : ℝ → ℝ} {f g : M → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    C.gamma f (φ ∘ g) = (deriv φ ∘ g) * C.gamma f g := by
  rw [C.gamma_symm hf (hφ.comp_contMDiff hg), C.gamma_chain_left hφ hg hf, C.gamma_symm hg hf]

/-- Constants have zero carré du champ in the first slot (`main.tex` lines 322–329). -/
theorem FirstOrderDiffusionCalculus.gamma_const_left (c : ℝ) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) : C.gamma (fun _ ↦ c) g = 0 := by
  have h1 : C.gamma (fun _ ↦ (1 : ℝ)) g = 0 := by
    have hleib := C.gamma_leibniz_left (f := fun _ ↦ (1 : ℝ)) (g := fun _ ↦ (1 : ℝ))
      contMDiff_const contMDiff_const hg
    have hmul : ((fun _ : M ↦ (1 : ℝ)) * fun _ : M ↦ (1 : ℝ)) = fun _ : M ↦ (1 : ℝ) := by
      ext; simp
    rw [hmul] at hleib
    ext x
    have hx := congrFun hleib x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.zero_apply, one_mul] at hx ⊢
    linarith
  have hc : (fun _ : M ↦ c) = c • (fun _ : M ↦ (1 : ℝ)) := by ext; simp
  rw [hc, C.gamma_smul_left c contMDiff_const hg, h1, smul_zero]

/-- Constants have zero carré du champ in the second slot. -/
theorem FirstOrderDiffusionCalculus.gamma_const_right {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (c : ℝ) : C.gamma f (fun _ ↦ c) = 0 := by
  rw [C.gamma_symm hf contMDiff_const, C.gamma_const_left c hf]

/-- Zero in the first slot of `Γ`. -/
theorem FirstOrderDiffusionCalculus.gamma_zero_left {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) : C.gamma 0 g = 0 :=
  C.gamma_const_left 0 hg

/-- Zero in the second slot of `Γ`. -/
theorem FirstOrderDiffusionCalculus.gamma_zero_right {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) : C.gamma f 0 = 0 :=
  C.gamma_const_right hf 0

/-- Negation in the first slot of `Γ`. -/
theorem FirstOrderDiffusionCalculus.gamma_neg_left {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    C.gamma (-f) g = -C.gamma f g := by
  rw [← neg_one_smul ℝ f, C.gamma_smul_left (-1) hf hg, neg_one_smul]

/-- Negation in the second slot of `Γ`. -/
theorem FirstOrderDiffusionCalculus.gamma_neg_right {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    C.gamma f (-g) = -C.gamma f g := by
  rw [← neg_one_smul ℝ g, C.gamma_smul_right (-1) hf hg, neg_one_smul]

/-- Subtraction in the first slot of `Γ`. -/
theorem FirstOrderDiffusionCalculus.gamma_sub_left {f₁ f₂ g : M → ℝ}
    (hf₁ : ContMDiff I 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I 𝓘(ℝ) ∞ f₂) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    C.gamma (f₁ - f₂) g = C.gamma f₁ g - C.gamma f₂ g := by
  have hneg : ContMDiff I 𝓘(ℝ) ∞ (-f₂) := hf₂.neg
  rw [sub_eq_add_neg, C.gamma_add_left hf₁ hneg hg, C.gamma_neg_left hf₂ hg, sub_eq_add_neg]

/-- Subtraction in the second slot of `Γ`. -/
theorem FirstOrderDiffusionCalculus.gamma_sub_right {f g₁ g₂ : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg₁ : ContMDiff I 𝓘(ℝ) ∞ g₁) (hg₂ : ContMDiff I 𝓘(ℝ) ∞ g₂) :
    C.gamma f (g₁ - g₂) = C.gamma f g₁ - C.gamma f g₂ := by
  have hneg : ContMDiff I 𝓘(ℝ) ∞ (-g₂) := hg₂.neg
  rw [sub_eq_add_neg, C.gamma_add_right hf hg₁ hneg, C.gamma_neg_right hf hg₂, sub_eq_add_neg]

/-- Finite sum linearity of `Γ` in the first slot. -/
theorem FirstOrderDiffusionCalculus.gamma_finset_sum_left {ι : Type*} (s : Finset ι)
    {f : ι → M → ℝ} {g : M → ℝ}
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (f i)) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    C.gamma (fun x ↦ ∑ i ∈ s, f i x) g = fun x ↦ ∑ i ∈ s, C.gamma (f i) g x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty, Pi.zero_def] using C.gamma_const_left 0 hg
  | insert a s ha ih =>
      have hfa : ContMDiff I 𝓘(ℝ) ∞ (f a) := hf a (Finset.mem_insert_self a s)
      have hfs : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ∑ i ∈ s, f i x) :=
        ContMDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) =
          f a + fun x ↦ ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [hsplit, C.gamma_add_left hfa hfs hg, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
      ext x
      simp only [Pi.add_apply, Finset.sum_insert ha]

/-- First-order `mvfderiv` dependence of `Γ`: if `mvfderiv I f₁ x = mvfderiv I f₂ x` and
`mvfderiv I g₁ x = mvfderiv I g₂ x`, then `Γ(f₁, g₁)(x) = Γ(f₂, g₂)(x)`. -/
theorem FirstOrderDiffusionCalculus.gamma_jet_mvfderiv {f₁ f₂ g₁ g₂ : M → ℝ} {x : M}
    (hf₁ : ContMDiff I 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I 𝓘(ℝ) ∞ f₂)
    (hg₁ : ContMDiff I 𝓘(ℝ) ∞ g₁) (hg₂ : ContMDiff I 𝓘(ℝ) ∞ g₂)
    (hdf : mvfderiv I f₁ x = mvfderiv I f₂ x) (hdg : mvfderiv I g₁ x = mvfderiv I g₂ x) :
    C.gamma f₁ g₁ x = C.gamma f₂ g₂ x := by
  refine C.gamma_jet hf₁ hf₂ hg₁ hg₂ ?_ ?_
  · ext v
    exact DFunLike.congr_fun hdf v
  · ext v
    exact DFunLike.congr_fun hdg v

/-- The quadratic carré du champ `Γ(f) := Γ(f, f)` (`main.tex` line 219). -/
def carreDuChampSq (f : M → ℝ) (x : M) : ℝ :=
  C.gamma f f x

/-- Unfolding lemma for `carreDuChampSq`. -/
theorem carreDuChampSq_def (f : M → ℝ) :
    carreDuChampSq C f = C.gamma f f := by
  rfl

/-- Pointwise evaluation of `carreDuChampSq`. -/
@[simp]
theorem carreDuChampSq_apply (f : M → ℝ) (x : M) :
    carreDuChampSq C f x = C.gamma f f x := by
  rfl

/-- The Bakry–Émery iterated carré du champ `Γ_2(f) := (1/2) L(Γ(f)) - Γ(f, L f)` defined via the
generator identity (`main.tex` Remark 4.2, lines 803–813). -/
def iteratedCarreDuChamp (f : M → ℝ) (x : M) : ℝ :=
  (1 / 2 : ℝ) * P.generator (C.gamma f f) x - C.gamma f (P.generator f) x

/-- Unfolding lemma for `iteratedCarreDuChamp`. -/
theorem iteratedCarreDuChamp_def (f : M → ℝ) :
    iteratedCarreDuChamp C f =
      fun x ↦ (1 / 2 : ℝ) * P.generator (C.gamma f f) x - C.gamma f (P.generator f) x := by
  rfl

/-- Pointwise evaluation of `iteratedCarreDuChamp`. -/
@[simp]
theorem iteratedCarreDuChamp_apply (f : M → ℝ) (x : M) :
    iteratedCarreDuChamp C f x =
      (1 / 2 : ℝ) * P.generator (C.gamma f f) x - C.gamma f (P.generator f) x := by
  rfl

/-- The polarized iterated carré du champ `Γ_2(f, g) := (1/4) (Γ_2(f + g) - Γ_2(f - g))`
(`main.tex` line 1070). -/
def polarizedIteratedCarreDuChamp (f g : M → ℝ) (x : M) : ℝ :=
  (1 / 4 : ℝ) * (iteratedCarreDuChamp C (f + g) x - iteratedCarreDuChamp C (f - g) x)

/-- Unfolding lemma for `polarizedIteratedCarreDuChamp`. -/
theorem polarizedIteratedCarreDuChamp_def (f g : M → ℝ) :
    polarizedIteratedCarreDuChamp C f g =
      fun x ↦
        (1 / 4 : ℝ) * (iteratedCarreDuChamp C (f + g) x - iteratedCarreDuChamp C (f - g) x) := by
  rfl

/-- Pointwise evaluation of `polarizedIteratedCarreDuChamp`. -/
@[simp]
theorem polarizedIteratedCarreDuChamp_apply (f g : M → ℝ) (x : M) :
    polarizedIteratedCarreDuChamp C f g x =
      (1 / 4 : ℝ) * (iteratedCarreDuChamp C (f + g) x - iteratedCarreDuChamp C (f - g) x) := by
  rfl

/-- The intrinsic extended pseudo-distance `d_Γ(x, y)` associated with the diffusion (`main.tex`
Section 3.1, `\eqref{eq:dual-dGamma}`):
`d_Γ(x, y) = sup { u(x) - u(y) : u ∈ C_c^∞(M), Γ(u, u) ≤ 1 a.e. }`. -/
def intrinsicDiffusionEdist (x y : M) : ℝ≥0∞ :=
  ⨆ (u : M → ℝ) (_ : ContMDiff I 𝓘(ℝ) ∞ u) (_ : HasCompactSupport u)
    (_ : ∀ᵐ z ∂μ, C.gamma u u z ≤ 1), ENNReal.ofReal (u x - u y)

/-- Unfolding lemma for `intrinsicDiffusionEdist`. -/
theorem intrinsicDiffusionEdist_def (x y : M) :
    intrinsicDiffusionEdist C x y =
      ⨆ (u : M → ℝ) (_ : ContMDiff I 𝓘(ℝ) ∞ u) (_ : HasCompactSupport u)
        (_ : ∀ᵐ z ∂μ, C.gamma u u z ≤ 1), ENNReal.ofReal (u x - u y) := by
  rfl

end FirstOrderAPI

/-! ### 5. Smooth compactly supported cutoffs and first-jet realization on `M` -/

section SmoothCutoffsAndJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
/-- For every compact set `K ⊆ M` on a `σ`-compact Hausdorff smooth manifold without boundary,
there exists a smooth compactly supported function `χ : M → ℝ` with values in `[0, 1]` that equals
`1` on an open neighborhood of `K`. -/
theorem exists_contMDiff_hasCompactSupport_eq_one_nhds [SigmaCompactSpace M]
    {K : Set M} (hK : IsCompact K) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      range χ ⊆ Icc 0 1 ∧ ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨W₁, hW₁_cpct, hKW₁⟩ := exists_compact_superset hK
  obtain ⟨W₂, hW₂_cpct, hW₁W₂⟩ := exists_compact_superset hW₁_cpct
  obtain ⟨χ, hχ_smooth, hχ_range, hχ_supp, hχ_one⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (I := I) (n := (⊤ : ℕ∞))
      (s := interior W₂) (t := W₁) isOpen_interior hW₁_cpct.isClosed hW₁W₂
  refine ⟨χ, hχ_smooth, ?_, hχ_range, interior W₁, isOpen_interior, hKW₁, fun x hx ↦
    (hχ_one x).mp (interior_subset hx)⟩
  refine HasCompactSupport.of_support_subset_isCompact hW₂_cpct ?_
  rw [hχ_supp]
  exact interior_subset

/-- **Prescribed first jet with compact support.** At every point `x ∈ M` and for every cotangent
functional `α : TangentSpace I x →L[ℝ] ℝ`, there exists a smooth compactly supported function
`f : M → ℝ` vanishing at `x` whose differential at `x` is `mvfderiv I f x = α`. -/
theorem exists_contMDiff_hasCompactSupport_mvfderiv_eq (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧ f x = 0 ∧ mvfderiv I f x = α := by
  set z₀ := extChartAt I x x
  have htarget : (extChartAt I x).target ∈ 𝓝 z₀ := extChartAt_target_mem_nhds (I := I) x
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp htarget
  let b : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hb_sub : closedBall z₀ b.rOut ⊆ (extChartAt I x).target :=
    (closedBall_subset_ball (show r / 2 < r by linarith)).trans hball
  -- `TangentSpace I x` is definitionally `E`, and `mvfderiv I f x = fderiv ℝ (f ∘ φ.symm) z₀`.
  let αE : E →L[ℝ] ℝ := α
  set w : E → ℝ := fun z ↦ b z * αE (z - z₀)
  have hw_smooth : ContDiff ℝ ∞ w :=
    b.contDiff.mul (αE.contDiff.comp (contDiff_id.sub contDiff_const))
  have hw_supp : tsupport w ⊆ closedBall z₀ b.rOut := by
    refine Subset.trans (tsupport_mul_subset_left (f := b) (g := fun z ↦ αE (z - z₀))) ?_
    rw [b.tsupport_eq]
  have hw_cpct : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ b.rOut)
      ((subset_tsupport w).trans hw_supp)
  obtain ⟨f, hf_smooth, hf_cpct, _, hf_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := x)
      hw_smooth hw_cpct (hw_supp.trans hb_sub)
  have hfx : f x = 0 := by
    have hx_src : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    have hzx : (extChartAt I x).symm z₀ = x := (extChartAt I x).left_inv hx_src
    rw [← hzx, hf_eq z₀ ((extChartAt I x).map_source hx_src)]
    simp [w]
  refine ⟨f, hf_smooth, hf_cpct, hfx, ?_⟩
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
  have hev : f ∘ (extChartAt I x).symm =ᶠ[𝓝 z₀] fun z ↦ αE (z - z₀) := by
    have h_in : ball z₀ b.rIn ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_self b.rIn_pos)
    filter_upwards [h_in] with z hz
    have hz_tgt : z ∈ (extChartAt I x).target :=
      hb_sub (ball_subset_closedBall (ball_subset_ball b.rIn_lt_rOut.le hz))
    dsimp only [Function.comp_apply]
    rw [hf_eq z hz_tgt]
    simp [w, b.one_of_mem_closedBall (ball_subset_closedBall hz)]
  have hfd : HasFDerivAt (fun z : E ↦ αE (z - z₀)) αE z₀ :=
    αE.hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const z₀)
  exact (hfd.congr_of_eventuallyEq hev).fderiv

end SmoothCutoffsAndJets

end Papers.arxiv_2601_17166

end
